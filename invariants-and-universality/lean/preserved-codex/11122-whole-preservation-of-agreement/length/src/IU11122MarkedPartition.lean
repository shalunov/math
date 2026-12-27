import IU11122MarkedRows

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {i j k x y b c u v w a d e f g p q r t s n l h o z μ ν η : V.obj}
variable {S X Y Z U H Q T R P J W I : V.obj}
variable {A B C D E F G K L M N₀ : N V}
variable {A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ I₀ J₀ H₀ K₀ : N V}

def MarkRows (V : ZFCModel.{0}) (S c b d T f J p g : V.obj) :=
  V.Map p V.omega J ∧ V.Map g V.omega c ∧ ∀ n, V.mem n V.omega →
      CellSlot V S b d T f n (V.ordered (V.app p n) (V.app g n))

theorem marked_occupied (rows : MarkRows V S c b d T f J p g)
    (mn : V.mem n V.omega) (my : V.mem y (V.app g n)) :
    ∃ i l r, V.mem i T ∧ V.atPair f i n ∧ MarkCell V b d i l r ∧ V.mem y S ∧ HalfHit V l r y := by
  rcases cell_slot_read (rows.2.2 _ mn) with ⟨_,_,eq⟩|⟨i,l,r,_,mi,edge,a,_,_,ev⟩
  · rw [eq] at my
    exact (V.laws.empty_spec _ my).elim
  exact ⟨i,l,r,mi,edge,a,(ev y).mp my⟩

theorem marked_partition (hs : ∀ y, V.mem y S ↔ SignedCut V y) (dy : Dyadic V d)
    (marks : ∀ i, V.mem i T ↔ MaximalMark V S u B.val d i) (mf : V.Map f T V.omega)
    (rows : MarkRows V S c B.val d T f J p g) :
    Apart V g ∧ ∀ n, V.mem n V.omega → V.sub (V.app g n) u := by
  constructor
  · intro n mn j jn y hj hn
    obtain ⟨i,l,r,mi,edge,a,sy,hy⟩ := marked_occupied rows (V.omega_ord.1 n mn _ jn) hj
    obtain ⟨k,v,w,mk,edge',a',_,hy'⟩ := marked_occupied rows mn hn
    have eq := maximal_unique hs dy ((marks _).mp mi) ((marks _).mp mk) a a' sy hy hy'
    subst k
    have e := (map_at mf edge).symm.trans (map_at mf edge')
    subst j
    let k : N V := ⟨n,mn⟩
    exact (lt_irrefl k) (N.lt.mpr jn)
  intro n mn y my
  obtain ⟨i,l,r,mi,_,a,sy,hy⟩ := marked_occupied rows mn my
  obtain ⟨_,_,_,_,sub,_⟩ := maximal_data dy ((marks _).mp mi) a
  exact sub _ sy hy

theorem marked_cost (hs : ∀ y, V.mem y S ↔ SignedCut V y)
    (rc : Rays V S c) (law : SignedRayLaw V S c η) (dy : Dyadic V d)
    (cat : OpenCatalog V J) (len : LengthGraph V J h)
    (marks : ∀ i, V.mem i T ↔ MaximalMark V S u B.val d i)
    (rows : MarkRows V S c B.val d T f J p g) (mn : V.mem n V.omega) :
    ScaledLength (boxScale B) (V.app h (V.app p n)) (V.app η (V.app g n)) := by
  rcases cell_slot_read (rows.2.2 _ mn) with ⟨_,eq,_⟩|⟨i,l,r,w,mi,_,a,ed,eq,ev⟩
  · rw [eq,pad_zero len cat]
    exact scaled_empty (box_scale_pos B) _
  obtain ⟨k,j,tag,cell,_⟩ := maximal_data dy ((marks _).mp mi) a
  rw [tag] at ed
  have hw := (doubleEnd_iff dy).mp ed
  have hlen := len.2 _ (rows.1.2 n mn).1
  rw [eq] at hlen ⊢
  exact enlarged_length_bound hs rc law (dy.pos k) cell hw (rows.2.1.2 _ mn).1 ev hlen

theorem marked_hits (hs : ∀ y, V.mem y S ↔ SignedCut V y) (dy : Dyadic V d)
    (op : OpenOnLine V S u) (hb : 0 < B)
    (marks : ∀ i, V.mem i T ↔ MaximalMark V S u B.val d i) (mf : V.Map f T V.omega)
    (inj : V.InjOn f T) (rows : MarkRows V S c B.val d T f J p g)
    (sy : V.mem y S) (my : V.mem y u) (by' : BoxBand B y) :
    ∃ n l w, V.mem n V.omega ∧ V.atPair p n (openPair V l w) ∧ OpenTest V l w y := by
  obtain ⟨t,l,r,mt,ct,hy⟩ := maximal_cover hs op hb sy my by' dy
  have tt := (marks _).mpr mt
  obtain ⟨mn,edge⟩ := mf.2 _ tt
  rcases cell_slot_read (rows.2.2 _ mn) with ⟨no,_⟩|⟨i,v,z,w,mi,edge',ci,ed,eq,_⟩
  · exact (no ⟨_,tt,edge⟩).elim
  obtain rfl := inj i t mi tt (map_at mf edge')
  obtain ⟨k,j,tag,a,_⟩ := maximal_data dy mt ct
  obtain ⟨k',j',tag',a',_⟩ := maximal_data dy mt ci
  obtain ⟨e₁,e₂⟩ := ordered_inj (M:=V) (tag.symm.trans tag')
  have e : k=k' := N.ext e₁
  subst k'
  have e : j=j' := N.ext e₂
  subst j'
  obtain rfl := tick_unique a.2.1 a'.2.1
  rw [tag] at ed
  have hw := (doubleEnd_iff dy).mp ed
  rw [← add_assoc] at hw
  have val := (rows.1.2 _ mn).2
  rw [eq] at val
  exact ⟨_,_,_,mn,val,hy.1,r,box_tick_step (dy.pos k) a.2.2 hw N.one_pos,hy.2⟩

end
end IU11122
