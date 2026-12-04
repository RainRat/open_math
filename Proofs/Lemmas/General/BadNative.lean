-- Pipeline test for lemma files: should FAIL (native_decide).
namespace OpenMath.Lemmas.BadNative

theorem big : 2 ^ 20 = 1048576 := by native_decide

end OpenMath.Lemmas.BadNative
