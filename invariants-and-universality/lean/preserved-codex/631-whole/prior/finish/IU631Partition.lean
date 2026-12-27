import IU631Tags33
open IU823 IU631
open IU823FO (Model)
open IU631FO (Iso)
open ZFSet (pair)
open InvariantsUniversality.Chapter6
noncomputable section
namespace IU631Final
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
universe u v w
variable {M : Model.{u}} {L : U} {Z : TransitiveZF L}
variable {α : Type v} {β : Type w} {A : Box Z α} {B : Box Z β}
variable {κ : Ordinal.{0}} {h : κ.toZFSet ∈ L} {n : ℕ}


open IU633FO IU631FO.Iso
variable (I : Iso M Z) (h : κ.toZFSet ∈ L) {b : Tag κ → ℕ}

theorem partition (p : Intervals Z h b) :
    ∃ P, (model M).partition M.omega (I.inn h) P ∧
      ∀ a, ∃ r, M.mem r P ∧ ∀ x, M.mem (I.tag h x) r ↔ b x = b a := by
  let T := K Z h
  let F (a : Tag κ) := ZFSet.range fun x : {x // b x = b a} => T.c x.val
  have mem (a x) : T.c x ∈ F a ↔ b x = b a := by
    unfold F
    rw [ZFSet.mem_range]
    exact ⟨fun ⟨t,e⟩ => (ki Z h e) ▸ t.property,fun k => ⟨⟨x,k⟩,rfl⟩⟩
  have vf : V T F := by
    apply V.subset T
    · intro a z hz
      obtain ⟨x,rfl⟩ := ZFSet.mem_range.mp hz
      exact (T.spec _).mpr ⟨_,rfl⟩
    · exact ((p.1.comp (f:=Prod.snd) (V.snd T T)).eq (p.1.up T)).congr fun _ =>
        (mem _ _).symm
  let P := I.inn vf.image
  let R (a) := I.inn (vf.memM a)
  let n (a) := (liftN (M:=M) (b a)).v
  let g := I.inn (vf.pairing p.1.v).image
  have inP (i) : M.mem i P ↔ ∃ a, i = R a := by
    unfold P
    rw [I.elem,I.back,ZFSet.mem_range]
    apply exists_congr
    intro a
    unfold R
    rw [← I.inj.eq_iff,I.back,eq_comm]
  have spec (a x) : M.mem (I.tag h x) (R a) ↔ b x = b a := by
    unfold R
    rw [I.elem,I.tagOut,I.back]
    exact mem _ _
  have inj (a c) : R a = R c ↔ b a = b c := by
    constructor
    · intro e; apply (spec _ _).mp; rw [← e]; exact (spec _ _).mpr rfl
    · intro e
      apply I.inj
      unfold R
      rw [I.back,I.back]
      unfold F
      rw [e]
  have graph (z) : M.mem z g ↔ ∃ a, z = M.ordered (R a) (n a) := by
    unfold g
    rw [I.elem,I.back,ZFSet.mem_range]
    apply exists_congr
    intro a
    unfold R n
    rw [← I.inj.eq_iff,I.ordered,I.lift,I.back,eq_comm]
  have edge {x y} (e : M.mem (M.ordered x y) g) : ∃ a, x = R a ∧ y = n a := by
    obtain ⟨a,k⟩ := (graph _).mp e
    exact ⟨a,IU823FO.op_inj (M:=M) k⟩
  have sub (a) : M.sub (R a) (I.inn h) := by
    intro x hx
    unfold R at hx
    rw [I.elem,I.back] at hx
    obtain ⟨t,e⟩ := ZFSet.mem_range.mp hx
    rw [I.elem,I.back,← e]
    exact (T.spec _).mpr ⟨_,rfl⟩
  refine ⟨P,⟨⟨g,⟨?_,?_,?_⟩,?_⟩,?_,?_⟩,fun a => ⟨_,(inP _).mpr ⟨a,rfl⟩,spec a⟩⟩
  · intro z hz
    obtain ⟨a,rfl⟩ := (graph _).mp hz
    exact (cart_spec (M:=M) _ _ _).mpr ⟨_,_,rfl,(inP _).mpr ⟨a,rfl⟩,(liftN _).ok⟩
  · intro x y z ky kz
    obtain ⟨a,rfl,rfl⟩ := edge ky
    obtain ⟨c,e,rfl⟩ := edge kz
    unfold n
    rw [(inj a c).mp e]
  · intro x hx
    obtain ⟨a,rfl⟩ := (inP _).mp hx
    exact ⟨_,(liftN _).ok,(graph _).mpr ⟨a,rfl⟩⟩
  · intro x y z kx ky
    obtain ⟨a,rfl,rfl⟩ := edge kx
    obtain ⟨c,rfl,e⟩ := edge ky
    apply (inj _ _).mpr
    have u := congrArg I.out e
    unfold n at u
    rw [I.lift,I.lift] at u
    exact IU1082.nat_injective u
  · intro i hi
    obtain ⟨a,rfl⟩ := (inP _).mp hi
    obtain ⟨d,hd⟩ := p.2.2 (b a)
    refine ⟨sub a,⟨_,tagMem I h d,?_⟩,?_⟩
    · intro x hx
      obtain ⟨t,rfl⟩ := (I.tags _ _).mp (sub a _ hx)
      exact (tagLess I h _ _).mpr (hd t ((spec a t).mp hx))
    · intro x y z hx hz xy yz
      obtain ⟨r,rfl⟩ := (I.tags _ _).mp (sub a _ hx)
      obtain ⟨t,rfl⟩ := (I.tags _ _).mp (sub a _ hz)
      obtain ⟨s,rfl⟩ := (I.tags _ _).mp ((tagOrd I h).1 _ (tagMem I h t) |>.1 _ yz)
      have er := (spec _ _).mp hx
      have et := (spec _ _).mp hz
      exact (spec _ _).mpr ((p.2.1 r s t ((tagLess I h _ _).mp xy).le
        ((tagLess I h _ _).mp yz).le (er.trans et.symm)).symm.trans er)
  · intro x hx
    obtain ⟨a,rfl⟩ := (I.tags _ _).mp hx
    refine ⟨_,(inP _).mpr ⟨a,rfl⟩,(spec a a).mpr rfl,?_⟩
    intro i hi k
    obtain ⟨c,rfl⟩ := (inP _).mp hi
    exact (inj _ _).mpr ((spec _ _).mp k).symm

end IU631Final
