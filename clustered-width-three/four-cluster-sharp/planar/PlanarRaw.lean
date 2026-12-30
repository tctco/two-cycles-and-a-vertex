import Raw
namespace PlanarFourRaw
open FourRaw

def first : Row := pump zero
def expected : Row := #[14,12,13,13,14,12,13,13,14,12,13,13,13,13,14,14,12,13,13,12,13,13,12,13]
theorem first_coords : first = expected := by native_decide
theorem planar_shift : pump first = first.map (fun x => x+12) := by native_decide
theorem ten_pumps : (List.range 10).foldl (fun r _ => pump r) first = first.map (fun x => x+120) := by native_decide
#print axioms first_coords
#print axioms planar_shift
#print axioms ten_pumps
end PlanarFourRaw
