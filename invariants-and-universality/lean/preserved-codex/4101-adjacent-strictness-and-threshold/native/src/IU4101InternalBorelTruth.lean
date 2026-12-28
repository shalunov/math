import IU4101Evaluation
import IU4101InternalProductTruth
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101CodedForce
open IU4102 IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]

def NorTruth (P G E T F n p : V) : Prop :=
  p ∈ P ∧ ∀ q : V, q ∈ P → Below G q p →
    ¬ (val T n q ∨ ∃ j : V, val E n j ∧ val F j q)

def TruthPiece (P G w E T D F : V) : Prop :=
  sub D w ∧ ∀ n : V, n ∈ D → (∀ j, val E n j → j ∈ D) ∧
    ∀ p : V, val F n p ↔ NorTruth P G E T F n p

def norTruthF (P G E T F n p : Nat) : IU4102.F :=
  both (.mem p P) (.all (.imp (.mem 0 (P+1)) (.imp (valF (G+1) 0 (p+1))
    (.imp (alt (valF (T+1) (n+1) 0)
      (ex (both (valF (E+2) (n+2) 0) (valF (F+2) 0 1)))) .bot))))

theorem norTruthS (s : Nat → V) (P G E T X n p : Nat) :
    sat (norTruthF P G E T X n p) s ↔ NorTruth (s P) (s G) (s E) (s T) (s X) (s n) (s p) := by
  simp only [norTruthF,NorTruth,Below,andS,exS,orS,sat,valS,push]

def truthPieceF (P G w E T D X : Nat) : IU4102.F :=
  both (subF D w) (.all (.imp (.mem 0 (D+1))
    (both (.all (.imp (valF (E+2) 1 0) (.mem 0 (D+2))))
      (.all (iffF (valF (X+2) 1 0) (norTruthF (P+2) (G+2) (E+2) (T+2) (X+2) 1 0))))))

theorem truthPieceS (s : Nat → V) (P G w E T D X : Nat) :
    sat (truthPieceF P G w E T D X) s ↔ TruthPiece (s P) (s G) (s w) (s E) (s T) (s D) (s X) := by
  simp only [truthPieceF,TruthPiece,subS,sat,andS,iffS,valS,norTruthS,push]

theorem norTruth_congr {P G E T F K n p : V}
    (agree : ∀ j q : V, val E n j → (val F j q ↔ val K j q)) :
    NorTruth P G E T F n p ↔ NorTruth P G E T K n p := by
  have go (q : V) : (val T n q ∨ ∃ j, val E n j ∧ val F j q) ↔
      (val T n q ∨ ∃ j, val E n j ∧ val K j q) :=
    or_congr_right (exists_congr fun j => and_congr_right fun hj => agree j q hj)
  exact ⟨fun h => ⟨h.1,fun q qp qpred m => h.2 q qp qpred ((go q).mpr m)⟩,
    fun h => ⟨h.1,fun q qp qpred m => h.2 q qp qpred ((go q).mp m)⟩⟩

theorem truthPiece_agree (H : ZF V) {P G w E T D X A Y : V}
    (wf : IU4101.Founded w E) (d : TruthPiece P G w E T D X)
    (a : TruthPiece P G w E T A Y) :
    ∀ n : V, n ∈ D → n ∈ A → ∀ p : V, val X n p ↔ val Y n p := by
  obtain ⟨B,hB⟩ := sep H D (fun n => n ∈ A ∧ ∃ p, ¬ (val X n p ↔ val Y n p))
    (both (.mem 0 1) (ex (.imp (iffF (valF 3 1 0) (valF 4 1 0)) .bot)))
    (push A (push X fun _ => Y))
    (by intros; simp only [andS,exS,iffS,sat,valS,push])
  intro n nd na p
  apply Classical.byContradiction
  intro wrong
  obtain ⟨m,mb,hm⟩ := wf B (fun z hz => d.1 z ((hB z).mp hz).1)
    (fun emp => emp n ((hB n).mpr ⟨nd,na,p,wrong⟩))
  obtain ⟨md,ma,r,disagrees⟩ := (hB m).mp mb
  have children : ∀ j q : V, val E m j → (val X j q ↔ val Y j q) := by
    intro j q edge
    apply Classical.byContradiction
    intro hj
    exact hm j edge ((hB j).mpr ⟨(d.2 m md).1 j edge,(a.2 m ma).1 j edge,q,hj⟩)
  exact disagrees (((d.2 m md).2 r).trans ((norTruth_congr children).trans ((a.2 m ma).2 r).symm))


theorem truth_relation (H : ZF V) (w P : V) (R : V → V → Prop) (code : IU4102.F)
    (args : Nat → V)
    (sem : ∀ n p z : V, sat code (push p (push n (push z (push w (push P args))))) ↔ R n p) :
    ∃ T : V, ∀ n p : V, val T n p ↔ n ∈ w ∧ p ∈ P ∧ R n p := by
  obtain ⟨B,hB⟩ := pairBound H w P
  let Q (z : V) : Prop := ∃ n p : V, n ∈ w ∧ p ∈ P ∧ pair z n p ∧ R n p
  obtain ⟨T,hT⟩ := sep H B Q
    (ex (ex (both (.mem 1 3) (both (.mem 0 4) (both (pairF 2 1 0) code)))))
    (push w (push P args)) (by
      intro z
      simp only [Q,exS,andS,sat,pairS,push]
      exact exists_congr fun n => exists_congr fun p => and_congr_right fun _ =>
        and_congr_right fun _ => and_congr_right fun _ => sem n p z)
  refine ⟨T,fun n p => ?_⟩
  constructor
  · rintro ⟨z,zT,zz⟩
    obtain ⟨_,n',p',hn,hp,zp,h⟩ := (hT z).mp zT
    obtain ⟨rfl,rfl⟩ := pairInj zz zp
    exact ⟨hn,hp,h⟩
  · rintro ⟨hn,hp,h⟩
    obtain ⟨z,zp⟩ := pairExists H n p
    exact ⟨z,(hT z).mpr ⟨hB n p z hn hp zp,n,p,hn,hp,zp,h⟩,zp⟩


theorem truthPiece_extend (H : ZF V) {P G w E T D X n : V}
    (d : TruthPiece P G w E T D X) (nw : n ∈ w) (nd : n ∉ D)
    (kids : ∀ j : V, val E n j → j ∈ D) :
    ∃ A Y, TruthPiece P G w E T A Y ∧ n ∈ A := by
  obtain ⟨A,hA⟩ := adjunction H D n
  let R (i p : V) : Prop :=
    (i ∈ D ∧ val X i p) ∨ (i = n ∧ NorTruth P G E T X i p)
  obtain ⟨Y,read⟩ := truth_relation H w P R
    (alt (both (.mem 1 8) (valF 9 1 0))
      (both (.eq 1 10) (norTruthF 4 5 6 7 9 1 0)))
    (push G (push E (push T (push D (push X fun _ => n)))))
    (by intros; simp only [R,orS,andS,sat,valS,norTruthS,push])
  have old (i p : V) (id' : i ∈ D) : val Y i p ↔ val X i p := by
    constructor
    · intro hi
      exact ((read i p).mp hi).2.2.elim And.right (fun k => (nd (k.1 ▸ id')).elim)
    · intro h
      exact (read i p).mpr ⟨d.1 i id',((d.2 i id').2 p |>.mp h).1,.inl ⟨id',h⟩⟩
  have new (p : V) : val Y n p ↔ NorTruth P G E T X n p := by
    constructor
    · intro h
      exact ((read n p).mp h).2.2.elim (fun l => (nd l.1).elim) And.right
    · exact fun h => (read n p).mpr ⟨nw,h.1,.inr ⟨rfl,h⟩⟩
  refine ⟨A,Y,⟨fun i h => ((hA i).mp h).elim (d.1 i) (fun e => e.symm ▸ nw),?_⟩,
    (hA n).mpr (.inr rfl)⟩
  intro i hi
  rcases (hA i).mp hi with id'|rfl
  · obtain ⟨below,readold⟩ := d.2 i id'
    exact ⟨fun j edge => (hA j).mpr (.inl (below j edge)),fun p =>
      (old i p id').trans ((readold p).trans
        (norTruth_congr (fun j q edge => (old j q (below j edge)).symm)))⟩
  · exact ⟨fun j edge => (hA j).mpr (.inl (kids j edge)),fun p =>
      (new p).trans (norTruth_congr (fun j q edge => (old j q (kids j edge)).symm))⟩

theorem boolean_eval (H : ZF V) {w E : V} (typ : IU4101.Matrix w E) (wf : IU4101.Founded w E)
    (P G T : V) : ∃ X : V, ∀ n : V, n ∈ w → ∀ p : V, val X n p ↔ NorTruth P G E T X n p := by
  let DPred (i : V) : Prop := ∃ A Y : V, TruthPiece P G w E T A Y ∧ i ∈ A
  obtain ⟨D,hD⟩ := sep H w DPred
    (ex (ex (both (truthPieceF 4 5 3 6 7 1 0) (.mem 2 1))))
    (push w (push P (push G (push E fun _ => T))))
    (by intros; simp only [DPred,exS,andS,truthPieceS,sat,push])
  let R (n p : V) : Prop := ∃ A Y : V, TruthPiece P G w E T A Y ∧ n ∈ A ∧ val Y n p
  obtain ⟨X,hX⟩ := truth_relation H w P R
    (ex (ex (both (truthPieceF 6 7 5 8 9 1 0) (both (.mem 3 1) (valF 0 3 2)))))
    (push G (push E fun _ => T))
    (by intros; simp only [R,exS,andS,truthPieceS,sat,valS,push])
  have owns (A Y : V) (h : TruthPiece P G w E T A Y) (i p : V) (hi : i ∈ A) :
      val Y i p ↔ val X i p := by
    constructor
    · intro v
      exact (hX i p).mpr ⟨h.1 i hi,((h.2 i hi).2 p |>.mp v).1,A,Y,h,hi,v⟩
    · intro v
      obtain ⟨_,_,A',Y',good,hi',read⟩ := (hX i p).mp v
      exact (truthPiece_agree H wf h good i hi hi' p).mpr read
  have whole : TruthPiece P G w E T D X := by
    refine ⟨fun i hi => ((hD i).mp hi).1,?_⟩
    intro i hi
    obtain ⟨_,A,Y,h,ia⟩ := (hD i).mp hi
    obtain ⟨kids,ev⟩ := h.2 i ia
    refine ⟨fun j edge => (hD j).mpr ⟨h.1 j (kids j edge),A,Y,h,kids j edge⟩,?_⟩
    exact fun p => (owns A Y h i p ia).symm.trans
      ((ev p).trans (norTruth_congr fun j q edge => owns A Y h j q (kids j edge)))
  have done : sub w D := by
    obtain ⟨B,hB⟩ := sep H w (fun i => i ∉ D) (.imp (.mem 0 1) .bot)
      (fun _ => D) (by intros; simp only [sat,push])
    intro i hi
    apply Classical.byContradiction
    intro bad
    obtain ⟨n,nb,min⟩ := wf B (fun j hj => ((hB j).mp hj).1)
      (fun hb => hb i ((hB i).mpr ⟨hi,bad⟩))
    obtain ⟨nw,nd⟩ := (hB n).mp nb
    obtain ⟨A,Y,good,na⟩ := truthPiece_extend H whole nw nd (fun j e =>
      Classical.byContradiction fun jd => min j e ((hB j).mpr ⟨(IU4101.matrixType typ e).2,jd⟩))
    exact nd ((hD n).mpr ⟨nw,A,Y,good,na⟩)
  exact ⟨X,fun n h => (whole.2 n (done n h)).2⟩

end IU4101CodedForce
