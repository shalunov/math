import IU13BShortReport

namespace IU13B.ModelBT.Wadge.Projective.Short.Certificate
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (L : Presentation P) {G : Set M.obj} (g : Generic P G)
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 2200000


/-- All extensions forbid equality. This predicate will only be used to
build the ground graph, never in the candidate test itself. -/
def Apart (M : ZFCModel.{0}) (E p a b : M.obj) :=
  ∀ q, M.atPair E q p → ¬ Bisim M E q a b

theorem dApart (M : ZFCModel.{0}) (E p a b : Nat) :
    M.D (fun s => Apart M (s E) (s p) (s a) (s b)) :=
  D.every ((D.atPair M (E+1) 0 (p+1)).imp (dBisim M (E+1) 0 (a+1) (b+1)).neg)

def Difference (M : ZFCModel.{0}) (E T p a b : M.obj) :=
  ∃ r x, M.atPair E r p ∧ IU11121.Extension.Reads M E r x a ∧
    ∀ s y, M.atPair E s r → IU11121.Extension.Reads M E s y b → Row M T s x y

def Separates (M : ZFCModel.{0}) (E T : M.obj) :=
  ∀ p a b, M.atPair E p p → Row M T p a b → ∀ q, M.atPair E q p →
    Difference M E T q a b ∨ Difference M E T q b a

def Clash (M : ZFCModel.{0}) (E T a : M.obj) :=
  ∃ b p q, M.atPair E q p ∧ (Row M T p a b ∨ Row M T p b a) ∧ Bisim M E q a b

theorem dClash (M : ZFCModel.{0}) (E T a : Nat) :
    M.D (fun s => Clash M (s E) (s T) (s a)) := by
  unfold Clash
  apply D.some
  apply D.some
  apply D.some
  exact (D.atPair M (E+3) 0 1).both (((dRow M (T+3) 1 (a+3) 2).either
    (dRow M (T+3) 1 2 (a+3))).both (dBisim M (E+3) 0 (a+3) 2))

theorem descends (h : Entry P p x a) : RawNameDescends M x a := by
  obtain ⟨t,_,b⟩ := h
  exact ⟨M.ordered x t,M.singleton x,b,(M.laws.pair_spec _ _ _).mpr (.inl rfl),
    (M.laws.pair_spec _ _ _).mpr (.inl rfl)⟩

theorem descent (h : Clash M L.edges T a) (t : Separates M L.edges T)
    (tr : M.isTrans D) (da : M.mem a D) :
    ∃ x, M.mem x D ∧ Clash M L.edges T x ∧ RawNameDescends M x a := by
  obtain ⟨b,p,q,l,w,m⟩ := h
  have v := (L.edge _ _).mp l
  have e := (diag L).mpr v.2.1
  have d : Difference M L.edges T q a b ∨ Difference M L.edges T q b a :=
    w.elim (fun k => t p a b e k q l) (fun k => (t p b a e k q l).symm)
  rcases d with ⟨r,x,hr,hx,k⟩|⟨r,y,hr,hy,k⟩
  · have z := (reads_iff L).mp hx
    obtain ⟨s,y,hs,hy,c⟩ := (bisim_step L v.1 m).1 _ _ ((L.edge _ _).mp hr) z
    exact ⟨x,trans_child tr da z,⟨y,s,s,(diag L).mpr hs.1,
      .inl (k _ _ ((L.edge _ _).mpr hs) ((reads_iff L).mpr hy)),c⟩,descends z⟩
  obtain ⟨s,x,hs,hx,c⟩ := (bisim_step L v.1 m).2 _ _ ((L.edge _ _).mp hr) ((reads_iff L).mp hy)
  exact ⟨x,trans_child tr da hx,⟨y,s,s,(diag L).mpr hs.1,
    .inr (k _ _ ((L.edge _ _).mpr hs) ((reads_iff L).mpr hx)),symmetric L hs.1 c⟩,descends hx⟩

theorem excludes (t : Separates M L.edges T) (w : Row M T p a b) : Apart M L.edges p a b := by
  intro q l e
  obtain ⟨D,hD,d⟩ := ground_transitive_cover M a
  obtain ⟨B,k⟩ := M.cut D (push L.edges (M.env T)) _ (dClash M 1 2 0)
  have m (x) : M.mem x B ↔ M.mem x D ∧ Clash M L.edges T x := k x
  have bad := (m a).mpr ⟨d,b,p,q,l,.inl w,e⟩
  obtain ⟨x,hx,u⟩ := raw_name_minimal hD (fun _ r => ((m _).mp r).1) ⟨a,bad⟩
  obtain ⟨dx,c⟩ := (m _).mp hx
  obtain ⟨y,dy,z,g⟩ := descent L c t hD dx
  exact u y ((m _).mpr ⟨dy,z⟩) g

end IU13B.ModelBT.Wadge.Projective.Short.Certificate
