import M10Decision
open Trichotomy Trichotomy.Algorithm
def emptyTables : Fin 0 → Table := Fin.elim0
theorem emptyOK : ValidTables emptyTables := ⟨Fin.elim0,fun i => i.elim0⟩
def oneTable : Fin 1 → Table := fun _ => ident
theorem oneOK : ValidTables oneTable := ⟨fun _ => 1,fun _ => represents_ident⟩
#eval Encodable.encode (Sum.inl ((0,0,[]),2,[]) : Trial 0)
#eval positive (alphabet 0) (tables emptyTables) ((0,0,[]),2,[])
#eval decideVF emptyTables emptyOK
#eval decideVF oneTable oneOK
