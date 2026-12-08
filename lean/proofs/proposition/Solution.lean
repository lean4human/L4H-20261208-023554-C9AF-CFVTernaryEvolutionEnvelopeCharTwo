-- trureturing-ref: ae730907a652f2aa2eabd563a82c9a38e038b9d3
import Target
import D5.S3.QuadraticForms.EvolutionAlgebras.CharTwoTernaryEnvelope

open D5.S3.QuadraticForms.EvolutionAlgebras.CharTwoTernaryEnvelope

theorem wishpool_solution : wishpool_target_prop := by
  intro K _ _
  obtain ⟨_, hcomm, _, _, _, hEnvelope, hMinimum⟩ := ternary_product_attains_six K
  obtain ⟨ν, f, hdim, hEvolution, hInjective, hProduct, hSpan⟩ := hEnvelope
  refine ⟨ternaryProduct K, hcomm,
    ⟨ν, f, hdim, hEvolution, ⟨hInjective, hProduct⟩, ?_⟩, ?_⟩
  · intro x y
    exact hSpan (Submodule.subset_span ⟨x, y, rfl⟩)
  · intro E _ _ _ ν f hEvolution ⟨hInjective, hProduct⟩
    exact hMinimum E ν f hEvolution hInjective hProduct
