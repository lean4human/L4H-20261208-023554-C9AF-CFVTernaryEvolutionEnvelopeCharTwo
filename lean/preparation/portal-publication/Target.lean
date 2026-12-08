import Mathlib.Algebra.CharP.Defs
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Pi

/-- A commutative bilinear product with a natural basis. -/
def CFVTernaryCharTwo.IsEvolutionProduct {K V : Type} [Field K]
    [AddCommGroup V] [Module K V] (μ : V →ₗ[K] V →ₗ[K] V) : Prop :=
  (∀ x y, μ x y = μ y x) ∧
    ∃ (ι : Type) (b : Module.Basis ι K V), ∀ i j, i ≠ j → μ (b i) (b j) = 0

/-- An injective linear map that preserves the source multiplication. -/
def CFVTernaryCharTwo.IsEmbedding {K A E : Type} [Field K]
    [AddCommGroup A] [Module K A] [AddCommGroup E] [Module K E]
    (μ : A →ₗ[K] A →ₗ[K] A) (ν : E →ₗ[K] E →ₗ[K] E) (f : A →ₗ[K] E) : Prop :=
  Function.Injective f ∧ ∀ x y, f (μ x y) = ν (f x) (f y)

/-- CFV Question 3.7 and KMV Question 42, in dimension three and characteristic two. -/
def wishpool_target_prop : Prop :=
  ∀ (K : Type) [Field K] [CharP K 2],
    let A := Fin 3 → K
    let W := (Fin 3 ⊕ Fin 3) → K
    ∃ (μ : A →ₗ[K] A →ₗ[K] A),
      (∀ x y, μ x y = μ y x) ∧
      (∃ (ν : W →ₗ[K] W →ₗ[K] W) (f : A →ₗ[K] W),
        Module.finrank K W = 6 ∧ CFVTernaryCharTwo.IsEvolutionProduct ν ∧
        CFVTernaryCharTwo.IsEmbedding μ ν f ∧
        ∀ x y, ν x y ∈ LinearMap.range f) ∧
      ∀ (E : Type) [AddCommGroup E] [Module K E] [FiniteDimensional K E]
        (ν : E →ₗ[K] E →ₗ[K] E) (f : A →ₗ[K] E),
        CFVTernaryCharTwo.IsEvolutionProduct ν → CFVTernaryCharTwo.IsEmbedding μ ν f →
          6 ≤ Module.finrank K E
