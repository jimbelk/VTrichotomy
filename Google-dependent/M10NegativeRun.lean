import M10Final

open Trichotomy Trichotomy.Algorithm
open scoped BinaryTree

namespace M10NegativeRun

def left : Entry := ⟨(.nil △ (.nil △ .nil)) △ .nil,((.nil △ .nil) △ .nil) △ .nil, Equiv.refl _⟩
def right : Entry := ⟨.nil △ (.nil △ (.nil △ .nil)),.nil △ ((.nil △ .nil) △ .nil),Equiv.refl _⟩
def lamp : Entry := ⟨.nil △ ((.nil △ .nil) △ .nil),.nil △ ((.nil △ .nil) △ .nil),
  Equiv.swap ⟨1,by decide⟩ ⟨2,by decide⟩⟩
def shift : Entry := ⟨.nil △ (.nil △ .nil),(.nil △ .nil) △ .nil,Equiv.refl _⟩

#eval (solve [left,right]).isSome
#eval (solve [lamp,shift]).isSome
end M10NegativeRun
