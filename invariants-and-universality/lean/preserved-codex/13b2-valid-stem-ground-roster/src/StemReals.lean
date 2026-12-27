import StemDescent
/-! The very same old real carries the very same written bits. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.StemCode
variable {V : ZFCModel.{0}}

variable {Q π f r D R i k : V.obj} {G : Set V.obj} (g : Generic (first V) G)

theorem paint_absolute (p : Book V Q π f) :
    let j := (emb g).j
    Paint (Ext g) (Ext g).empty (j f) (j R) (j i) (j k) ↔
      Paint V V.empty f R i k := by
  let e := emb g
  dsimp only
  rw [← lift_empty e]
  constructor
  · rintro ⟨y,b,h,u,v⟩
    have l : (Ext g).mem y (e.j Q) := (pair_domain (lift_map e p.2.1) u).1
    have t : (Ext g).mem b (e.j (C V)) := (pair_domain (lift_map e p.2.1) u).2
    obtain ⟨q,_,rfl⟩ := (e.members _ _).mp l
    obtain ⟨c,_,rfl⟩ := (e.members _ _).mp t
    refine ⟨q,c,(e.graph _ _ _).mp h,(e.graph _ _ _).mp u,?_⟩
    rcases v with z | ⟨x,z,bx⟩
    · exact .inl (e.inj _ _ z)
    obtain ⟨j,hj,rfl⟩ := (e.members _ _).mp bx
    exact .inr ⟨j,e.inj _ _ (z.trans (succ_image g j).symm),hj⟩
  · rintro ⟨q,c,h,u,v⟩
    refine ⟨_,_,(e.graph _ _ _).mpr h,(e.graph _ _ _).mpr u,?_⟩
    rcases v with z | ⟨x,z,bx⟩
    · exact .inl (congrArg e.j z)
    exact .inr ⟨_,(congrArg e.j z).trans (succ_image g x),(e.mem _ _).mpr bx⟩

theorem written_down (p : Book V Q π f)
    (w : Written (Ext g) ((emb g).j π) ((emb g).j f) ((emb g).j R) ((emb g).j r)) :
    Written V π f R r := by
  intro i k hi hk
  exact (bit_absolute (emb g) π r i k).symm.trans
    ((w _ _ (((emb g).mem _ _).mpr hi) (((emb g).mem _ _).mpr hk)).trans (paint_absolute g p))

theorem old_roster_code {d : V.obj} (p : Book V Q π f) (a : Decoder V Q π f d)
    {U L : (Ext g).obj} (s : (Ext g).sub U ((emb g).j Q)) (l : Roster (Ext g) U L) :
    ∃ r, V.mem r (C V) ∧
      Written (Ext g) ((emb g).j π) ((emb g).j f) L ((emb g).j r) ∧
      (emb g).j (V.app d r) = L := by
  let e := emb g
  obtain ⟨z,hz,w⟩ := write_real (lift_book g p).1 (e.j f) L
  obtain ⟨τ,rfl⟩ := as_name g z
  obtain ⟨r,hr,eq⟩ := no_new_real g τ (((Ext g).laws.power_spec _ _).mp hz)
  have u : e.j r = g.name τ := eq
  refine ⟨r,hr,u.symm ▸ w,?_⟩
  rw [← decode_absolute g a hr,u]
  exact recover_roster (lift_book g p) (lift_decoder g a) s l hz w

end IU13B2.Dyadic.StemCode
