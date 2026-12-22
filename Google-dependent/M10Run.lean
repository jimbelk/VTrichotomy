import M10Final

open Trichotomy Trichotomy.Algorithm
open scoped BinaryTree

namespace M10Run

def identityEntry : Entry := ⟨.nil,.nil,Equiv.refl _⟩
def swapEntry : Entry := ⟨.nil △ .nil,.nil △ .nil,Equiv.swap ⟨0,by decide⟩ ⟨1,by decide⟩⟩

def shiftEntry : Entry :=
  ⟨.nil △ (.nil △ .nil),(.nil △ .nil) △ .nil,Equiv.refl _⟩

/-- Summarize the output without printing the entire grammar. -/
def summary (D : List Entry) :=
  (solve D).map fun o => (o.rank,o.representatives.length,o.kernel.length,o.grammar.asRules.length)

#eval summary []
#eval summary [identityEntry]
#eval summary [swapEntry]
#eval (solve [shiftEntry]).map fun o =>
  (o.rank, o.representatives.length, o.kernel.length, List.ofFn o.basis, o.grammar.asRules.length)
#eval sameRay (0,1,[false,true]) (2,1,[false,true,false,true])
#eval sameRay (0,1,[false,true]) (0,0,[false])
end M10Run
