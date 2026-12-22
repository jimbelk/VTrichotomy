import TrichotomyCertificate
open Trichotomy Trichotomy.Algorithm
#eval (seek (fun n : ℕ => decide (n = 37)) ⟨37,by decide⟩).val
#eval (tryFirst (fun n : ℕ => decide (n = 37)) ⟨37,by decide⟩ [0,1,7]).val
#eval (tryFirst (trial (rows [])) (termination (valid [])) []).val.isLeft

namespace AuditRuns
open scoped BinaryTree
def e : Entry := ⟨.nil,.nil,Equiv.refl _⟩
def s : Entry := ⟨.nil △ .nil,.nil △ .nil,Equiv.swap ⟨0,by decide⟩ ⟨1,by decide⟩⟩
#eval (solve [e,e]).map fun o => (o.rank,o.representatives.length,o.kernel.length)
#eval (solve [s,s]).map fun o => (o.rank,o.representatives.length,o.kernel.length)
#eval (solve [s,e]).map fun o => (o.rank,o.representatives.length,o.kernel.length)
#eval (solve [s]).map fun o => (o.rank,o.representatives,o.kernel)
def lengthTest (u v : List Bool) := u.length == v.length
def dead : Algorithm.Grammar ℕ Bool :=
  ⟨[(0,[]),(1,[true])],[],[(0,1,2),(1,1,1)]⟩
#eval (List.range 5).map fun n => (dead.saturated lengthTest 0 n,
  dead.saturated lengthTest 1 n,dead.saturated lengthTest 2 n)
#eval dead.stage 4 0
def colliding : Algorithm.Grammar ℕ Bool :=
  ⟨[(0,[true]),(0,[false]),(0,[]),(0,[false,true])],[],[]⟩
#eval (colliding.saturated lengthTest 0 2,colliding.stage 2 0)
#eval (colliding.decorate lengthTest 2).stage 3 (0,[true])
end AuditRuns
namespace CheckNontrivial
open scoped BinaryTree
def rightSwap : Entry :=
  ⟨.nil △ (.nil △ .nil),.nil △ (.nil △ .nil),Equiv.swap ⟨1,by decide⟩ ⟨2,by decide⟩⟩
def data := [rightSwap]
def rowsR := rows data


#eval Encodable.encode (simpleTrial 0)
#eval basisCheck (alphabet 0) (tables (rows [])) (simpleTrial 0)
#eval basisCheck (alphabet data.length) (tables rowsR) (simpleTrial data.length)
def trialAt (n : ℕ) :=
  let p : Positive := ((0,0,[]),n,[])
  let L := alphabet data.length
  let T := tables rowsR
  (positive L T p, distinctWords T (kernelList L T p))
#eval trialAt 2
#eval trialAt 3
end CheckNontrivial
