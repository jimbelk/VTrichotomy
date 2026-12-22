import M10Reduced
open Trichotomy Trichotomy.Algorithm

namespace M10Examples
def leftTable : Table :=
  [([false,false],[false,false,false]),([false,true,false],[false,false,true]),
   ([false,true,true],[false,true]),([true],[true])]
def rightTable : Table :=
  [([false],[false]),([true,false],[true,false,false]),([true,true,false],[true,false,true]),
   ([true,true,true],[true,true])]
def lamp : Table :=
  [([false],[false]),([true,false,false],[true,false,true]),
    ([true,false,true],[true,false,false]),([true,true],[true,true])]
def shiftTable : Table :=
  [([false],[false,false]),([true,false],[false,true]),([true,true],[true])]

def swapTable : Table := [([false],[true]),([true],[false])]
def swapFamily : Fin 1 → Table := fun _ => swapTable

#eval decide (sepTest leftTable rightTable [false,false] [true,false])
#eval decide (trapTest lamp shiftTable [[false]] 3)
#eval decide (sepTest leftTable leftTable [false,false] [true,false])
#eval isId (compose swapTable swapTable)
#eval isId (compose leftTable (flip leftTable))
#eval positive (alphabet 1) (tables swapFamily) ((0,0,[]),2,[])
#eval reducedTest (program (alphabet 1) (tables swapFamily) (0,0,[])).grammar
end M10Examples
