import IU1772ThinProfiles
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Thin
open IUActualGroundForcing ZFSet
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}


def Matrix (U R : ZFSet.{u}) (v : El t → ZFSet.{u}) :=
  ∀ j : El t, payload U R j.val = v j

theorem Matrix.read {v : El t → ZFSet.{u}} (m : Matrix U R v) (j : El t)
    (h : x ∈ U) : x ∈ v j ↔ pair j.val x ∈ R := by
  rw [← m j,payload_iff,and_iff_right h]

theorem patterns (W : Space M) (W' : Space N) (sub : M ⊆ N) (sh : NoShort M N t)
    (H : Hyp M D L) (hn : Indexed M n) (reg : Regular M n) (dn : D ∈ n) (hi : i ∈ D)
    (ht : Indexed M t) (nt : Next M n t) (he : Indexed M e) (xm : X ∈ M)
    (it : Indexed N t) (rt : Regular N t) (am : A ∈ N) (lm : F ∈ N)
    {b g : El t → ZFSet.{u}} (enc : Encoded N b) (bx : ∀ j, b j ∈ X)
    (gm : ∀ j, g j ∈ M) (tier : ∀ j, Tier M e t n (b j) (g j))
    (r : Matrix e A b) (s : Matrix (prod e t) F g) :
    Bounded t (pioneers t e A F) := by
  intro k kt
  obtain ⟨um,l⟩ := early W W' sub sh H hn reg dn hi ht nt he xm enc bx
    (fun j => (tier j).1) (fun j => (tier j).2.2.1) r kt
  obtain ⟨hm,q,qm,d⟩ := profiles_size W H hn reg dn hi ht nt kt um l
  refine pioneer_bound W' it rt nt.1 kt (sub he.1) am lm rfl (sub um) (sub hm)
    ⟨_,sub qm,d⟩ ?_
  intro j jt
  let y : El t := ⟨j,jt⟩
  have u := tier y
  have bm := W.down xm (bx y)
  exact describe_total W sub hn.1 um (W.down ht.1 kt) bm (gm y) u.2.2.1
    (lower_size W H hn reg he ht bm (gm y) u)
    (fun _ h => r.read y (collect_iff.mp h).1)
    (fun _ h _ l => s.read y (pair_mem_prod.mpr ⟨(collect_iff.mp h).1,rt.1.1.1 _ kt _ l⟩))

def cap (t e F : ZFSet.{u}) :=
  pairSep (fun i y => ∃ a ∈ e, pair i (pair a y) ∈ F) t t

def leastBound (t R : ZFSet.{u}) :=
  pairSep (fun i k => Bounds t R i k ∧ ∀ v ∈ k, ¬Bounds t R i v) t t

theorem cap_mem (W : Space N) (tm : t ∈ N) (em : e ∈ N) (fm : F ∈ N) :
    cap t e F ∈ N :=
  let v := two em fm
  relation W tm tm v _ (Test.someIn W (parameter v 0).up.up
    (markTest W Slot.new.up.up Slot.new Slot.new.up (parameter v 1).up.up.up))

theorem least_mem (W : Space N) (tm : t ∈ N) (rm : R ∈ N) : leastBound t R ∈ N :=
  let v := two tm rm
  relation W tm tm v _
    ((boundTest W (parameter v 0).up.up (parameter v 1).up.up Slot.new.up Slot.new).and
      (Test.every W Slot.new (boundTest W (parameter v 0).up.up.up
        (parameter v 1).up.up.up Slot.new.up.up Slot.new).not))

theorem least_bounded (ot : OrdinalSet t) (h : High t t) (b : Bounded t R) :
    Bounded t (leastBound t R) := by
  intro i k
  obtain ⟨x,l,f⟩ := ot.least (b i k)
  obtain ⟨y,p,s⟩ := h _ l.1
  exact ⟨y,p,fun a _ u => (f _ ⟨(rel_pair.mp u).2.1,(rel_pair.mp u).2.2⟩).symm ▸ s⟩

theorem cap_bound (W : Space M) (H : Hyp M D L) (ht : Indexed M t) (rt : Regular M t)
    {a f : El t → ZFSet.{u}} (am : ∀ j, a j ∈ M) (fm : ∀ j, f j ∈ M)
    (tier : ∀ j, Tier M e t t (a j) (f j)) (r : Matrix (prod e t) R f) :
    Bounded t (cap t e R) := by
  intro i it
  let j : El t := ⟨i,it⟩
  obtain ⟨k,l,s⟩ := tier_bound W H ht rt (am j) (fm j) (tier j)
  refine ⟨k,l,?_⟩
  intro y yt u
  obtain ⟨_,_,x,xe,w⟩ := rel_pair.mp u
  exact s x y ((r.read j (pair_mem_prod.mpr ⟨xe,yt⟩)).mpr w)

end MixedBV.Ground.Relative.Native.Signed.Fusion.Thin
end
