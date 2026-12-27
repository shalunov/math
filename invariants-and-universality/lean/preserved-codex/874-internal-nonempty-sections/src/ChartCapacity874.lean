import ChartFine874
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000
open IU16410 IU823FO Classical
noncomputable section
universe u
namespace IU874.Link
variable {B : Model.{u}} {Γ : Type u} {A : Ctx B Γ}
variable {p q : Fn B} {n : N B}
open IU.SmallTests
open IU.SmallTests.DMeasure
open IU821FO (Cyl pow stretch)
open IU892Transfer (native bits Fair)
variable {X : Type u} [L.Structure X] {w mu c a b s x y K T : X}
variable (Z : IU.SmallTests.ZF X) (hw : Omega w)
local notation "R" => native Z hw

open IU821FO (slice size Copies)
theorem paid_embedding (hc : CantorSpace c w) (h : Fair Z hw mu c)
    (aK : BorelSet K c w) (d : N R) (p : PositiveAt mu K (1 : N R).v (pow d).v)
    (n : N R) : ∃ P : N R → Prop,
      (∀ v, P v → ∃ y, y ∈ₘ K ∧ v = Cyl (bits Z hw y) n) ∧
      IU821FO.Embeds (IU821FO.Level n) (Copies P d) := by
  obtain ⟨J,_,g⟩ := IU892Transfer.bits_image Z hw hc aK.1
  let Q := fun t : IU823FO.Real R => t.v ∈ₘ J
  have u : IU821FO.Region R Q := fun r => r.v.mem (V.const (M:=R) J)
  let P := slice Q n
  have l : IU821FO.LocalPred R P := IU821FO.slice_local u n
  have Pn : IU821FO.Card P (size Q n) := IU821FO.size_card u n
  obtain ⟨A,e⟩ := IU823FO.sep c (l (IU821FO.cylD (FnV.rd (V.root R)).tape (Num.const n)))
  have lA : IU892Transfer.Region c (fun x => P (Cyl (bits Z hw x) n)) A := e
  obtain ⟨b,hb,hc'⟩ := hc
  have a : BorelSet A c w := by
    refine IU.SmallTests.DMeasure.Level.borel Z hw hb hc' n.ok ⟨fun x m => ((lA x).mp m).1,?_⟩
    intro s hs x y hx hy t f
    obtain ⟨m,v⟩ := (lA x).mp hx
    refine (lA y).mpr ⟨hy,?_⟩
    change P (Cyl (bits Z hw y) n)
    rw [← IU821FO.cyl_eq (IU892Transfer.sub_agree Z hw ((hc' x).mp m) ((hc' y).mp hy) hb n hs t f)]
    exact v
  have s : Sub K A := fun x m =>
    (lA x).mpr ⟨aK.1 _ m,bits Z hw x,rfl,(g x (aK.1 _ m)).mpr m⟩
  have j := Probability.mono Z hw h.1 aK a s p
  have m := (h.2 n _ P Pn (by rintro _ ⟨t,rfl,_⟩; exact ⟨t,rfl⟩) A lA 1 d).mp j
  refine ⟨P,?_,(IU821FO.embeds_iff (IU821FO.level_count n)
    (IU821FO.copy_count l Pn d)).mpr (le_of_lt m)⟩
  rintro _ ⟨t,rfl,v⟩
  obtain ⟨q,f⟩ := IU892Transfer.tape_graph Z hw hb t
  exact ⟨_,(g _ ((hc' _).mpr q)).mp (by rw [f]; exact v),by rw [f]⟩

#print axioms paid_embedding
end IU874.Link
