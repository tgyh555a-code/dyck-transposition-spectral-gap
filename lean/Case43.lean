import FiniteData
namespace DyckGraph
set_option maxRecDepth 12000
set_option maxHeartbeats 32000000

def vs43 : List (Vertex 4 3) :=
  ([
    {0,1,2}, {0,1,3}, {0,1,4}, {0,1,5}, {0,1,6}, {0,1,7},
    {0,2,3}, {0,2,4}, {0,2,5}, {0,2,6}, {0,2,7}, {0,3,4},
    {0,3,5}, {0,3,6}, {0,3,7}, {0,4,5}, {0,4,6}, {0,4,7},
    {0,5,6}, {0,5,7}, {1,2,3}, {1,2,4}, {1,2,5}, {1,2,6},
    {1,2,7}, {1,3,4}, {1,3,5}, {1,3,6}, {1,3,7}, {1,4,5},
    {1,4,6}, {1,4,7}, {1,5,6}, {1,5,7}, {2,3,4}, {2,3,5},
    {2,3,6}, {2,3,7}, {2,4,5}, {2,4,6}, {2,4,7}, {2,5,6},
    {2,5,7}, {3,4,5}, {3,4,6}, {3,4,7}, {3,5,6}, {3,5,7}] : List (Finset (Fin 8))).map (checked (a:=4) (r:=3) (by decide))

theorem nodup_43 : vs43.Nodup := by decide +kernel

theorem complete_43 : vs43.toFinset = Finset.univ := by
  exact enumeration _ nodup_43 (by rw [count_43]; decide +kernel)

theorem checked_43 : schur (matrix vs43 112 9) 1 vs43 = true := by
  decide +kernel

#print axioms checked_43
#print axioms complete_43
end DyckGraph
