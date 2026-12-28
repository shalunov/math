import IU1772CaptureBound
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Capture
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

theorem larger_book (sub : C ⊆ U) (k : K ∈ books M C t) : K ∈ books M U t := by
  obtain ⟨s,m,b⟩ := books_iff.mp k
  refine books_iff.mpr ⟨?_,m,?_⟩
  · intro z p
    obtain ⟨x,h,y,l,rfl⟩ := mem_prod.mp (s p)
    exact pair_mem_prod.mpr ⟨h,sub l⟩
  intro x h
  have eq : Signed.Cell U K x = Signed.Cell C K x := by
    apply ZFSet.ext
    intro y
    exact payload_iff.trans (Iff.trans
      ⟨fun k => ⟨(pair_mem_prod.mp (s k.2)).2,k.2⟩,fun k => ⟨sub k.1,k.2⟩⟩ payload_iff.symm)
  rw [eq]
  exact b x h

def parts (M K X : ZFSet.{u}) :=
  pairSep (fun k z => split M k fun _ p => split M p fun _ f => z ∈ f) K X

theorem parts_mem (W : Space M) (km : K ∈ M) (xm : X ∈ M) : parts M K X ∈ M := by
  have v := two km xm
  exact relation W km xm v _ (splitTest W (ctx := (root M (push K (fun _ => X))).more.more)
    Slot.new.up (fun w _ p => split M p fun _ f => w.1 ∈ f)
    (splitTest W (ctx := (root M (push K (fun _ => X))).more.more.more.more)
      Slot.new (fun w _ f => w.2.2.1 ∈ f) (Test.mem Slot.new.up.up.up.up Slot.new)))

theorem parts_row (k : pair a (pair b f) ∈ K) (am : a ∈ M) (bm : b ∈ M) (fm : f ∈ M)
    (W : Space M) (s : f ⊆ X) :
    payload X (parts M K X) (pair a (pair b f)) = f := by
  apply ZFSet.ext
  intro z
  rw [payload_iff,parts,rel_pair,split_iff,split_iff]
  exact ⟨fun q => q.2.2.2.2.2.2.2,
    fun p => ⟨s p,k,s p,am,W.pairing bm fm,bm,fm,p⟩⟩

theorem bounded_entries (W : Space M) (h : Hyp M D L) (c : Capacity M n t e)
    (cm : C ∈ M) (p : Fits M e (raw M C n t e)) (k : K ∈ books M (raw M C n t e) t) :
    ∃ s ∈ e, ∀ a b f, pair a (pair b f) ∈ K → f ⊆ entries s t := by
  have ix := alphabet W c
  have kt := matrix_small W h c p k
  obtain ⟨sub,km,_⟩ := books_iff.mp k
  have ik := indexed_below W c.upper.idx km kt
  have m := parts_mem W km ix.1
  have row {a b f} (k : pair a (pair b f) ∈ K) :
      payload (entries e t) (parts M K (entries e t)) (pair a (pair b f)) = f ∧
        Below M f t := by
    obtain ⟨a',v⟩ := pair_mem_prod.mp (sub k)
    obtain ⟨b',r⟩ := pair_mem_prod.mp v
    obtain ⟨s,fm,I,ini,_,u⟩ := short_iff.mp r
    have v := c.lower.rt.1.1
    have it := v.1 _ c.lower.nt _ ini
    exact ⟨parts_row k (W.down (W.prod c.lower.tm c.lower.tm) a') (W.down cm b') fm W s,
      compose_injections W fm (W.down c.lower.tm it) c.lower.tm u
        (identity_below W (W.down c.lower.tm it) (fun _ => v.1 _ it _))⟩
  have b := join_family W h ik c.upper.idx ix m (by
    intro y k
    obtain ⟨a,_,p,l,rfl⟩ := mem_prod.mp (sub k)
    obtain ⟨b,_,f,_,rfl⟩ := mem_prod.mp l
    rw [(row k).1]
    exact (row k).2)
  have ym := collect_mem W ix.1 km m
  have tm := c.lower.tm
  have v : Fits M t K := ⟨km,kt⟩
  have bound := v.prod W tm c.upper.sq ⟨tm,identity_below W tm (fun _ x => x)⟩
  have a := compose_injections W ym bound.1 tm b bound.2
  obtain ⟨s,se,l⟩ := first_bound W (c.index W) c.upper.rt c.upper.idx c.upper.nt c.upper.reg.1.1
    (letters_mem W tm) ym (fun _ z => (collect_iff.mp z).1) a
  refine ⟨s,se,?_⟩
  intro a b f k x y
  rw [← (row k).1] at y
  obtain ⟨z,u⟩ := payload_iff.mp y
  exact l (collect_iff.mpr ⟨z,_,k,u⟩)

end MixedBV.Ground.Relative.Native.Signed.Fusion.Capture
end
