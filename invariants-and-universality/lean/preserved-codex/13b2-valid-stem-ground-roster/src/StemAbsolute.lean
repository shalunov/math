import StemLift
/-! The same formula with the same parameters decodes exactly the same
graph. Surjectivity onto extension reals is used for the decoder's domain. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.StemCode
variable {V : ZFCModel.{0}}

variable {B : ZFCModel.{0}} (e : Inclusion V B)

theorem bit_absolute (π r i k : V.obj) :
    Bit B (e.j π) (e.j r) (e.j i) (e.j k) ↔ Bit V π r i k := by
  apply transferEx e
  intro b
  rw [address_iff,address_iff,← e.ordered,e.graph]

variable {G : Set V.obj} (g : Generic (first V) G)
variable {Q π f d r : V.obj}

theorem real_image : (emb g).j (C V) = C (Ext g) := real_space g

theorem succ_image (j : V.obj) :
    (emb g).j (V.succ j) = (Ext g).succ ((emb g).j j) := old_succ (pres V) g j

theorem read_absolute (π f r i q : V.obj) :
    let j := (emb g).j
    Read (Ext g) (Ext g).omega (Ext g).empty (C (Ext g)) (j π) (j f) (j r) (j i) (j q) ↔
    Read V V.omega V.empty (C V) π f r i q := by
  dsimp only
  rw [read_iff,read_iff,← lift_empty (emb g),← real_image g]
  refine and_congr (bit_absolute (emb g) _ _ _ _) (transferEx (emb g) ?_)
  intro c
  refine and_congr ((emb g).graph _ _ _) (transferAll (emb g) (X := V.omega) ?_)
  intro x
  rw [← succ_image g,bit_absolute,(emb g).mem]

theorem decode_absolute (a : Decoder V Q π f d) (hr : V.mem r (C V)) :
    (Ext g).app ((emb g).j d) ((emb g).j r) = (emb g).j (V.app d r) := by
  obtain ⟨_,_,m⟩ := a.1
  exact lift_app (emb g) m hr

theorem lift_decoder (a : Decoder V Q π f d) :
    let j := (emb g).j
    Decoder (Ext g) (j Q) (j π) (j f) (j d) := by
  let j := emb g
  obtain ⟨T,t,m⟩ := a.1
  refine ⟨⟨_,lift_product j t,?_⟩,?_⟩
  · rw [← real_image g]
    exact lift_power_map j m
  intro u hu
  rw [← real_image g] at hu
  obtain ⟨r,hr,rfl⟩ := (j.members _ _).mp hu
  rw [decode_absolute g a hr]
  have b := a.2 _ hr
  constructor
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := (j.members _ _).mp hz
    obtain ⟨i,q,hi,hq,rfl⟩ := b.1 _ hx
    exact ⟨_,_,(j.mem _ _).mpr hi,(j.mem _ _).mpr hq,j.ordered _ _⟩
  · intro y z hy hz
    obtain ⟨i,hi,rfl⟩ := (j.members V.omega _).mp hy
    obtain ⟨q,hq,rfl⟩ := (j.members _ _).mp hz
    exact ((j.graph _ _ _).trans (b.2 _ _ hi hq)).trans (read_absolute g _ _ _ _ _).symm

theorem decoder_graph (a : Decoder V Q π f d) (u R : (Ext g).obj) :
    (Ext g).atPair ((emb g).j d) u R ↔
      ∃ r, V.mem r (C V) ∧ (emb g).j r = u ∧ (emb g).j (V.app d r) = R := by
  obtain ⟨_,_,m⟩ := a.1
  constructor
  · intro h
    obtain ⟨t,ht,l⟩ := ((emb g).members _ _).mp h
    obtain ⟨r,hr,rfl⟩ := m.1 _ ht
    rw [(emb g).ordered] at l
    exact ⟨_,hr,ordered_inj (M := Ext g) l⟩
  · rintro ⟨r,hr,rfl,rfl⟩
    exact ((emb g).graph _ _ _).mpr (m.2 _ hr).2

end IU13B2.Dyadic.StemCode
