import FiniteData
namespace DyckGraph
set_option maxRecDepth 12000
set_option maxHeartbeats 32000000

def vs33 : List (Vertex 3 3) :=
  ([
    {0,1,2}, {0,1,3}, {0,1,4}, {0,1,5}, {0,1,6}, {0,2,3},
    {0,2,4}, {0,2,5}, {0,2,6}, {0,3,4}, {0,3,5}, {0,3,6},
    {0,4,5}, {0,4,6}, {1,2,3}, {1,2,4}, {1,2,5}, {1,2,6},
    {1,3,4}, {1,3,5}, {1,3,6}, {1,4,5}, {1,4,6}, {2,3,4},
    {2,3,5}, {2,3,6}, {2,4,5}, {2,4,6}] : List (Finset (Fin 7))).map (checked (a:=3) (r:=3) (by decide))

theorem nodup_33 : vs33.Nodup := by decide +kernel

theorem complete_33 : vs33.toFinset = Finset.univ := by
  exact enumeration _ nodup_33 (by rw [count_33]; decide +kernel)

theorem checked_33 : schur (matrix vs33 54 5) 1 vs33 = true := by
  decide +kernel

#print axioms checked_33
#print axioms complete_33
end DyckGraph
