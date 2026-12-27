import IUActualIndiscernibleGroundFragment

/-! Hereditary names and check names over the actual ground level. -/

noncomputable section
namespace IU.CardinalFoundation.Relative.Internal.Forcing
open IUActualGroundForcing IUActualGroundForcing.Membership
universe u
attribute [local instance] structureOnX

def Block (C d : ZFSet.{u}) :=
  ∀ a ∈ d, ∀ z ∈ a, ∃ y ∈ d, ∃ p ∈ C, z = ZFSet.pair y p

def blockCode (C d : Tm) : Fm :=
  Ab d fun a => Ab a fun z => Eb d fun y => Eb C fun p => equal z (pack y p)

def IsName (X C a : ZFSet.{u}) := ∃ d ∈ X, Block C d ∧ a ∈ d

def IsCheck (X C a b : ZFSet.{u}) :=
  ∃ d ∈ X, CheckFormula.Valid X C d ∧ ZFSet.pair a b ∈ d

variable {I : Type} {C a b : Fn.{u} I}

theorem name_def (hc : DF C) (ha : DF a) :
    DP (I := I) (fun W v => IsName W.X (C W v) (a W v)) :=
  eval_def (E (fun d => both (blockCode (free 0) d) (member (free 1) d)) 0)
    ((emptyEnv.add ha).add hc)

theorem check_def (hc : DF C) (ha : DF a) (hb : DF b) :
    DP (I := I) (fun W v => IsCheck W.X (C W v) (a W v) (b W v)) :=
  eval_def (E (fun d => both (validGraph (free 0) d) (member (pack (free 1) (free 2)) d)) 0)
    (((emptyEnv.add hb).add ha).add hc)

variable (W : World.{u}) (P : InternalForcing W.X)

theorem check_iff {x y : ZFSet.{u}} (hx : x ∈ W.X) :
    IsCheck W.X P.carrier x y ↔ y = checkName P x := by
  constructor
  · rintro ⟨d,_,v,h⟩
    exact CheckFormula.value_eq P W.groundChecks.toGroundBase v h
  · rintro rfl
    obtain ⟨d,hd,v,_,_,h⟩ := checkGraph P W.groundChecks hx
    exact ⟨d,hd,v,CheckFormula.value_eq P W.groundChecks.toGroundBase v h ▸ h⟩

theorem block_sound {d x : ZFSet.{u}} (h : Block P.carrier d) (hx : x ∈ d) :
    HereditaryName P x := by
  induction x using (InvImage.wf ZFSet.rank wellFounded_lt).induction with
  | h x ih =>
    rw [hereditaryName_iff]
    intro z hz
    obtain ⟨y,hy,p,hp,rfl⟩ := h x hx z hz
    exact ⟨y,⟨_,hp⟩,rfl,ih y (child_rank hz) hy⟩

theorem name_iff {x : ZFSet.{u}} (hx : x ∈ W.X) :
    IsName W.X P.carrier x ↔ HereditaryName P x := by
  constructor
  · rintro ⟨d,_,h,t⟩
    exact block_sound W P h t
  intro hn
  induction x using (InvImage.wf ZFSet.rank wellFounded_lt).induction with
  | h x ih =>
    have v := DF.var.{u} (I := Fin 3)
    obtain ⟨φ,t⟩ := eval_def
      (both (blockCode (free 2) (free 0)) (Eb (free 0) fun y => Eb (free 2) fun p =>
        equal (free 1) (pack y p)) 0)
      (((emptyEnv.add (v 2)).add (v 1)).add (v 0))
    let c : W.X := ⟨_,P.carrier_mem⟩
    have spec (d z : W.X) : φ.Realize (Fin.cons d (Fin.cons z ![c])) ↔
        Block P.carrier d.val ∧ ∃ y ∈ d.val, ∃ p ∈ P.carrier, z.val = ZFSet.pair y p := t W _
    have total (z : W.X) (hz : z.val ∈ x) :
        ∃ d : W.X, φ.Realize (Fin.cons d (Fin.cons z ![c])) := by
      obtain ⟨y,p,e,hy⟩ := (hereditaryName_iff P x).mp hn z.val hz
      have edge : ZFSet.pair y p.val ∈ x := e ▸ hz
      obtain ⟨d,hd,hb,h⟩ := ih y (child_rank edge) (P.child_mem hx edge) hy
      exact ⟨⟨_,hd⟩,(spec _ _).mpr ⟨hb,y,h,p.val,p.property,e⟩⟩
    obtain ⟨_,_,s,hs,cover⟩ :=
      W.H.bounded_collection W.inc W.good W.bound W.small ⟨x,hx⟩ ![c] φ total
    refine ⟨_,W.ins hx (W.big s.property),?_,ZFSet.mem_insert _ _⟩
    intro a ha z hz
    rcases ZFSet.mem_insert_iff.mp ha with rfl|ha
    · let z' : W.X := ⟨_,W.tr.mem_trans hz hx⟩
      obtain ⟨d,hd,φd⟩ := cover z' hz
      obtain ⟨y,hy,h⟩ := ((spec d z').mp φd).2
      exact ⟨y,ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_sUnion.mpr ⟨d.val,hd,hy⟩)),h⟩
    · obtain ⟨d,hd,had⟩ := ZFSet.mem_sUnion.mp ha
      let d' : W.X := ⟨_,W.tr.mem_trans hd s.property⟩
      obtain ⟨w,_,hw⟩ := ((hs d').mp hd).2
      obtain ⟨y,hy,h⟩ := ((spec d' w).mp hw).1 a had z hz
      exact ⟨y,ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_sUnion.mpr ⟨d,hd,hy⟩)),h⟩

end IU.CardinalFoundation.Relative.Internal.Forcing
