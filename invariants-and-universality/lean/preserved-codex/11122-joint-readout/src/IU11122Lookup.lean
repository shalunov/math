import IU11122BitStream

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}

variable {ρ m : V.obj}

def Matches (V : ZFCModel.{0}) (D t i : V.obj) :=
  ∃ v, V.atPair t i v ∧ V.sub v D

def Winner (V : ZFCModel.{0}) (D t m a : V.obj) :=
  V.mem a m ∧ (a = V.empty ∨ Matches V D t a) ∧
    ∀ i, V.mem i m → Matches V D t i → ¬ V.mem a i

theorem dWinner (V : ZFCModel.{0}) (D t m a : Nat) :
    V.D (fun z => Winner V (z D) (z t) (z m) (z a)) := by
  unfold Winner Matches
  repeat' first | apply ZFCModel.D.atom | apply ZFCModel.D.both | apply ZFCModel.D.either | apply ZFCModel.D.sub |
    apply ZFCModel.D.atPair | apply ZFCModel.D.some | apply ZFCModel.D.neg | apply ZFCModel.D.imp | apply ZFCModel.D.every
  all_goals treeCode V; exact 0

theorem winner_exists (D t : V.obj) (mm : V.mem m V.omega) (ne : m ≠ V.empty) :
    ∃ a, Winner V D t m a := by
  obtain ⟨S,hS⟩ := V.cut m (push D (V.env t)) (fun z => Matches V (z 1) (z 2) (z 0))
    (by unfold Matches; apply ZFCModel.D.some; exact (ZFCModel.D.atPair V 3 1 0).both (ZFCModel.D.sub V 0 2))
  by_cases ex : ∃ i, V.mem i m ∧ V.mem i S
  · obtain ⟨i,hi,si,top⟩ := bounded_last V S mm ex
    exact ⟨i,hi,.inr ((hS _).mp si).2,fun k hk h => top k hk ((hS k).mpr ⟨hk,h⟩)⟩
  have mp := N.lt.mp ((N.pos (a := (⟨m,mm⟩ : N V))).mpr ne)
  exact ⟨V.empty,mp,.inl rfl,fun k hk h => (ex ⟨k,hk,(hS k).mpr ⟨hk,h⟩⟩).elim⟩

theorem winner_unique (mm : V.mem m V.omega)
    (ra : Winner V D t m a) (rd : Winner V D t m d) : a = d := by
  rcases V.omega_ord.2.2 _ _ (V.omega_ord.1 _ mm _ ra.1) (V.omega_ord.1 _ mm _ rd.1)
      with e|l|l
  · exact e
  · exact (ra.2.2 d rd.1 (rd.2.1.resolve_left (fun e => V.laws.empty_spec _ (e ▸ l))) l).elim
  · exact (rd.2.2 a ra.1 (ra.2.1.resolve_left (fun e => V.laws.empty_spec _ (e ▸ l))) l).elim

def Lookup (V : ZFCModel.{0}) (L e D n q : V.obj) :=
  ∃ m w t a, Digit V L e n m w t ∧ Winner V D t m a ∧ q = V.ordered a m

theorem dLookup (V : ZFCModel.{0}) (L e D n q : Nat) :
    V.D (fun z => Lookup V (z L) (z e) (z D) (z n) (z q)) := by
  unfold Lookup
  repeat' first | apply dDigit | apply dWinner | apply ZFCModel.D.some | apply ZFCModel.D.both | apply ZFCModel.D.orderedEq

theorem lookup_total (lx : Lexicon V J A L) (ec : V.Map e V.omega V.omega)
    (D : V.obj) (mn : V.mem n V.omega) :
    ∃ q, Lookup V L e D n q ∧ ∃ a m, Ratio V.toSets q a m := by
  obtain ⟨m,w,t,dt,mm,ne,_⟩ := decode_letter lx ec mn
  obtain ⟨a,h⟩ := winner_exists D t mm ne
  exact ⟨_,⟨m,w,t,a,dt,h,rfl⟩,a,m,V.omega_ord.1 _ mm _ h.1,mm,ne,rfl⟩

theorem lookup_unique (lx : Lexicon V J A L) (ec : V.Map e V.omega V.omega)
    (mn : V.mem n V.omega) (hq : Lookup V L e D n q) (hr : Lookup V L e D n r) : q = r := by
  obtain ⟨m,w,t,dt,mm,_⟩ := decode_letter lx ec mn
  obtain ⟨_,_,_,a,da,ha,rfl⟩ := hq
  obtain ⟨_,_,_,b,db,hb,rfl⟩ := hr
  obtain ⟨rfl,rfl,rfl⟩ := digit_unique lx.2.1 ec dt da
  obtain ⟨rfl,rfl,rfl⟩ := digit_unique lx.2.1 ec dt db
  rw [winner_unique mm ha hb]

theorem local_lookup (lx : Lexicon V J A L) (ec : V.Map e V.omega V.omega)
    (md : V.Map D J V.two)
    (mn : V.mem n V.omega) (hq : Lookup V L e D n q) :
    ∃ w, FiniteSubset V.toSets w J ∧ ∀ f F, V.Map f V.omega V.omega → V.Map F J V.two →
      V.app e n = V.app f n →
      (∀ i, V.mem i w → V.app D i = V.app F i) → Lookup V L f F n q := by
  obtain ⟨m,w,t,dt,_,_,fin,hw⟩ := decode_letter lx ec mn
  obtain ⟨m₁,w₁,t₁,a,da,ra,rfl⟩ := hq
  obtain ⟨rfl,rfl,rfl⟩ := digit_unique lx.2.1 ec da dt
  refine ⟨_,fin,fun f F ec' mf en eq => ?_⟩
  have changeHit (i) : Matches V D t₁ i ↔ Matches V F t₁ i := by
    apply exists_congr
    intro v
    apply and_congr_right
    intro ev
    obtain ⟨_,_,_,mv,ee⟩ := hw _ ev
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) ee
    rw [graph_sub mv md fin.1,graph_sub mv mf fin.1]
    exact forall_congr' fun j => forall_congr' fun hj => by rw [eq j hj]
  obtain ⟨b,eb,lb⟩ := da
  exact ⟨_,_,_,a,⟨b,(en.symm.trans (map_at ec eb)) ▸ (ec'.2 _ mn).2,lb⟩,
    ⟨ra.1,ra.2.1.imp_right (changeHit _).mp,fun i hi h => ra.2.2 i hi ((changeHit _).mpr h)⟩,rfl⟩

end
end IU11122
