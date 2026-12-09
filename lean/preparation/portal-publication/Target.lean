import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.LinearAlgebra.Matrix.DotProduct

open Matrix
open scoped BigOperators Kronecker ComplexOrder

variable {G I : Type} [Group G] [Fintype G] [Fintype I] [DecidableEq I]

noncomputable def HanLiuTwirling.twirl (pi : G →* Matrix.unitaryGroup I ℂ) (X : Matrix I I ℂ) : Matrix I I ℂ :=
  (Fintype.card G : ℂ)⁻¹ • ∑ g, (pi g : Matrix I I ℂ) * X * star (pi g : Matrix I I ℂ)

noncomputable def HanLiuTwirling.PhaseRetrievable (Phi : Matrix I I ℂ → Matrix I I ℂ)
    (M : Submodule ℂ (I → ℂ)) : Prop :=
  ∀ x ∈ M, ∀ y ∈ M,
    Phi (vecMulVec x (star x)) = Phi (vecMulVec y (star y)) →
      vecMulVec x (star x) = vecMulVec y (star y)

noncomputable def HanLiuTwirling.pr (Phi : Matrix I I ℂ → Matrix I I ℂ) : ℕ :=
  sSup {k | ∃ M : Submodule ℂ (I → ℂ),
    Module.finrank ℂ M = k ∧ HanLiuTwirling.PhaseRetrievable Phi M}

noncomputable def HanLiuTwirling.IsCode (pi : G →* Matrix.unitaryGroup I ℂ) (M : Submodule ℂ (I → ℂ)) : Prop :=
  ∃ P : Matrix I I ℂ, star P = P ∧ P * P = P ∧ LinearMap.range P.mulVecLin = M ∧
    ∃ c : G → G → ℂ, ∀ g h,
      P * star (pi g : Matrix I I ℂ) * (pi h : Matrix I I ℂ) * P = c g h • P

noncomputable def HanLiuTwirling.beta (pi : G →* Matrix.unitaryGroup I ℂ) : ℕ :=
  sSup {k | ∃ M : Submodule ℂ (I → ℂ), Module.finrank ℂ M = k ∧ HanLiuTwirling.IsCode pi M}

noncomputable def HanLiuTwirling.frameLength (k : ℕ) : ℕ :=
  sInf {n | ∃ f : Fin n → (Fin k → ℂ), ∀ x y : Fin k → ℂ,
    (∀ j, ‖dotProduct x (star (f j))‖ = ‖dotProduct y (star (f j))‖) →
      vecMulVec x (star x) = vecMulVec y (star y)}

noncomputable def HanLiuTwirling.Irreducible {n : ℕ} (rho : G →* Matrix.unitaryGroup (Fin n) ℂ) : Prop :=
  0 < n ∧ ∀ M : Submodule ℂ (Fin n → ℂ),
    (∀ g x, x ∈ M → (rho g : Matrix (Fin n) (Fin n) ℂ) *ᵥ x ∈ M) → M = ⊥ ∨ M = ⊤

noncomputable def HanLiuTwirling.Inequivalent {n k : ℕ} (rho : G →* Matrix.unitaryGroup (Fin n) ℂ)
    (sigma : G →* Matrix.unitaryGroup (Fin k) ℂ) : Prop :=
  ¬ ∃ T : (Fin n → ℂ) ≃ₗ[ℂ] (Fin k → ℂ), ∀ g x,
    T ((rho g : Matrix (Fin n) (Fin n) ℂ) *ᵥ x) =
      (sigma g : Matrix (Fin k) (Fin k) ℂ) *ᵥ T x

noncomputable def HanLiuTwirling.blockRep {d : ℕ} {n : Fin d → ℕ}
    (rho : ∀ i, G →* Matrix.unitaryGroup (Fin (n i)) ℂ) (m : Fin d → ℕ) :
    G →* Matrix.unitaryGroup (Σ i, Fin (m i) × Fin (n i)) ℂ where
  toFun g := ⟨blockDiagonal' (fun i =>
    (1 : Matrix (Fin (m i)) (Fin (m i)) ℂ) ⊗ₖ (rho i g : Matrix _ _ ℂ)), by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    simp only [Matrix.star_eq_conjTranspose, Matrix.blockDiagonal'_conjTranspose,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.blockDiagonal'_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    simp only [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp (rho _ g).property,
        Matrix.one_kronecker_one]
    change blockDiagonal' (1 : ∀ i : Fin d, Matrix (Fin (m i) × Fin (n i)) (Fin (m i) × Fin (n i))
        ℂ) = 1
    exact Matrix.blockDiagonal'_one⟩
  map_one' := by
    apply Subtype.ext
    simp only [MonoidHom.map_one, Submonoid.coe_one, Matrix.one_kronecker_one]
    change blockDiagonal' (1 : ∀ i : Fin d, Matrix (Fin (m i) × Fin (n i)) (Fin (m i) × Fin (n i))
        ℂ) = 1
    exact Matrix.blockDiagonal'_one
  map_mul' g h := by
    apply Subtype.ext
    simp only [map_mul, Submonoid.coe_mul, ← Matrix.blockDiagonal'_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]

def wishpool_target_prop : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (d : ℕ) (n m : Fin d → ℕ)
    (rho : ∀ i, G →* Matrix.unitaryGroup (Fin (n i)) ℂ),
    (∀ i, HanLiuTwirling.Irreducible (rho i)) →
    (∀ i j, i ≠ j → HanLiuTwirling.Inequivalent (rho i) (rho j)) →
    (∀ i, 1 ≤ m i) → ∀ k : ℕ,
    HanLiuTwirling.frameLength k ≤ d → d < HanLiuTwirling.frameLength (k + 1) →
    HanLiuTwirling.pr (HanLiuTwirling.twirl (HanLiuTwirling.blockRep rho m)) = max (HanLiuTwirling.beta (HanLiuTwirling.blockRep rho m)) k
