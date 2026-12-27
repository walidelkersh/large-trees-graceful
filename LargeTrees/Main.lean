import LargeTrees.BoundedSkeleton.Class1
import LargeTrees.LongChains.Class3
import LargeTrees.LongChains.Class4
import LargeTrees.ManyLeaves.Class2

/-! Younso's main theorem from the reduction: Class 1 (`BoundedSkeleton.class1_holds`), Class 2 (`ManyLeaves.class2_holds`),
Class 3 (`LongChains.class3_holds`) and Class 4 (`LongChains.class4_holds`). -/

namespace LargeTrees

/-- **Younso's main theorem**: every sufficiently large tree is graceful. -/
theorem large_trees_graceful : MainStatement := reduction BoundedSkeleton.class1_holds ManyLeaves.class2_holds LongChains.class3_holds LongChains.class4_holds

end LargeTrees
