-- Pipeline test for lemma files: should PASS.
namespace OpenMath.Lemmas.PipelineTest

theorem two_add_two : 2 + 2 = 4 := rfl

theorem em' (p : Prop) : p ∨ ¬ p := Classical.em p

end OpenMath.Lemmas.PipelineTest
