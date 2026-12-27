import FreeWordNormalize16410

/-! Genuine two-signed letters, and the raw reduced-word inclusion
for a subalphabet on these same carrier objects. No group
multiplication or universal property on these words is asserted. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7200000
set_option maxRecDepth 6700

namespace IU16410.FreeWord
open ZFCModel
variable {M : ZFCModel.{0}}

structure Signed (M : ZFCModel.{0}) (A S opp : M.obj) : Prop where
  letters : M.Product A M.two S
  map : M.Map opp S S
  negZero : ∀ x, M.mem x A → M.app opp (M.ordered x M.empty) = M.ordered x M.one
  negOne : ∀ x, M.mem x A → M.app opp (M.ordered x M.one) = M.ordered x M.empty

private theorem zero_sign (M : ZFCModel.{0}) : M.mem M.empty M.two :=
  (M.mem_succ _ _).mpr (.inl ((M.mem_succ _ _).mpr (.inr rfl)))

private theorem one_sign (M : ZFCModel.{0}) : M.mem M.one M.two :=
  (M.mem_succ _ _).mpr (.inr rfl)

private theorem sign_cases {i : M.obj} (hi : M.mem i M.two) : i = M.empty ∨ i = M.one := by
  rcases (M.mem_succ _ _).mp hi with h|h
  · rcases (M.mem_succ _ _).mp h with h|h
    · exact (M.laws.empty_spec i h).elim
    · exact .inl h
  · exact .inr h

private def Flip (M : ZFCModel.{0}) (z o x y : M.obj) : Prop :=
  ∃ a, (x = M.ordered a z ∧ y = M.ordered a o) ∨ (x = M.ordered a o ∧ y = M.ordered a z)

theorem signed_exists (A : M.obj) : ∃ S opp, Signed M A S opp := by
  obtain ⟨S,letters⟩ := M.cartesian A M.two
  obtain ⟨opp,rel⟩ := M.relate S S (push M.empty (M.env M.one))
    (fun s => Flip M (s 2) (s 3) (s 0) (s 1)) (by unfold Flip; sets16410)
  change M.Rel S S opp (Flip M M.empty M.one) at rel
  have atZero (a : M.obj) (ha : M.mem a A) : M.mem (M.ordered a M.empty) S :=
    (letters _).mpr ⟨a,_,ha,zero_sign M,rfl⟩
  have atOne (a : M.obj) (ha : M.mem a A) : M.mem (M.ordered a M.one) S :=
    (letters _).mpr ⟨a,_,ha,one_sign M,rfl⟩
  obtain ⟨m,_⟩ := Rel.map rel (fun x hx => by
    obtain ⟨a,i,ha,hi,rfl⟩ := (letters _).mp hx
    rcases sign_cases hi with e|e
    · subst i
      refine ⟨M.ordered a M.one,atOne a ha,⟨a,.inl ⟨rfl,rfl⟩⟩,?_⟩
      rintro y _ ⟨b,⟨eb,rfl⟩|⟨eb,_⟩⟩
      · rw [(ordered_inj eb).1]
      · exact (M.succ_ne M.empty (ordered_inj eb).2.symm).elim
    · subst i
      refine ⟨M.ordered a M.empty,atZero a ha,⟨a,.inr ⟨rfl,rfl⟩⟩,?_⟩
      rintro y _ ⟨b,⟨eb,_⟩|⟨eb,rfl⟩⟩
      · exact (M.succ_ne M.empty (ordered_inj eb).2).elim
      · rw [(ordered_inj eb).1])
  exact ⟨S,opp,letters,m,fun a ha => map_at m
    ((rel.2 _ _ (atZero a ha) (atOne a ha)).mpr ⟨a,.inl ⟨rfl,rfl⟩⟩),
    fun a ha => map_at m ((rel.2 _ _ (atOne a ha) (atZero a ha)).mpr ⟨a,.inr ⟨rfl,rfl⟩⟩)⟩

theorem Signed.involutive {A S opp : M.obj} (P : Signed M A S opp) :
    ∀ x, M.mem x S → M.app opp (M.app opp x) = x := by
  intro x hx
  obtain ⟨a,i,ha,hi,rfl⟩ := (P.letters _).mp hx
  rcases sign_cases hi with e|e
  · rw [e,P.negZero _ ha,P.negOne _ ha]
  · rw [e,P.negOne _ ha,P.negZero _ ha]

theorem Signed.no_fixed {A S opp : M.obj} (P : Signed M A S opp) :
    ∀ x, M.mem x S → M.app opp x ≠ x := by
  intro x hx
  obtain ⟨a,i,ha,hi,rfl⟩ := (P.letters _).mp hx
  rcases sign_cases hi with e|e
  · rw [e,P.negZero _ ha]
    exact fun h => M.succ_ne M.empty (ordered_inj h).2
  · rw [e,P.negOne _ ha]
    exact fun h => M.succ_ne M.empty (ordered_inj h).2.symm

private theorem widen {A B n f : M.obj} (F : M.Map f n A) (incl : M.sub A B) :
    M.Map f n B :=
  ⟨F.1,fun i hi => ⟨incl _ (F.2 i hi).1,(F.2 i hi).2⟩⟩

theorem Signed.subletters {A B S T p q : M.obj} (P : Signed M A S p) (Q : Signed M B T q)
    (sub : M.sub A B) : M.sub S T := by
  intro x hx
  obtain ⟨a,i,ha,hi,rfl⟩ := (P.letters _).mp hx
  exact (Q.letters _).mpr ⟨a,i,sub _ ha,hi,rfl⟩

theorem Signed.same_flip {A B S T p q : M.obj} (P : Signed M A S p) (Q : Signed M B T q)
    (sub : M.sub A B) {x : M.obj} (hx : M.mem x S) : M.app p x = M.app q x := by
  obtain ⟨a,i,ha,hi,rfl⟩ := (P.letters _).mp hx
  rcases sign_cases hi with e|e
  · rw [e,P.negZero _ ha,Q.negZero _ (sub _ ha)]
  · rw [e,P.negOne _ ha,Q.negOne _ (sub _ ha)]

private theorem flip_graph_iff {A B S T p q x y : M.obj}
    (P : Signed M A S p) (Q : Signed M B T q) (sub : M.sub A B) (hx : M.mem x S) :
    M.atPair p x y ↔ M.atPair q x y := by
  have e := P.same_flip Q sub hx
  exact ⟨fun h => (e.symm.trans (map_at P.map h)) ▸ (Q.map.2 _ (P.subletters Q sub _ hx)).2,
    fun h => (e.trans (map_at Q.map h)) ▸ (P.map.2 _ hx).2⟩

theorem signed_subword {A B S T p q w : M.obj}
    (P : Signed M A S p) (Q : Signed M B T q) (sub : M.sub A B)
    (W : Code M S M.omega p w) : Code M T M.omega q w := by
  obtain ⟨n,f,rfl,hn,F,red⟩ := W
  refine ⟨n,f,rfl,hn,widen F (P.subletters Q sub),fun i j x y e px py h => ?_⟩
  exact red i j x y e px py ((flip_graph_iff P Q sub (pair_domain F px).2).mpr h)

theorem signed_substep {A B S T p q w a out : M.obj}
    (P : Signed M A S p) (Q : Signed M B T q) (sub : M.sub A B)
    (W : Code M S M.omega p w) (h : Step M p w a out) : Step M q w a out := by
  obtain ⟨n,f,rfl,_,F,_⟩ := W
  obtain ⟨m,v,k,g,ew,eu,step⟩ := h
  obtain ⟨em,ev⟩ := ordered_inj ew
  subst m v out
  have flip (i b : M.obj) (hit : M.atPair f i b) : M.atPair p b a ↔ M.atPair q b a :=
    flip_graph_iff P Q sub (pair_domain F hit).2
  refine ⟨n,f,k,g,rfl,rfl,?_⟩
  rcases step with ⟨ep,pre,b,pb,ba⟩|⟨ep,pre,last,no⟩
  · exact .inl ⟨ep,pre,b,pb,(flip _ _ pb).mp ba⟩
  · exact .inr ⟨ep,pre,last,fun ⟨i,b,e,pb,ba⟩ => no ⟨i,b,e,pb,(flip _ _ pb).mpr ba⟩⟩

/-- The inclusion into a larger signed alphabet is a genuine internal
injective map, and the very same normalization trace remains valid.
This is not a group homomorphism assertion. -/
theorem signed_word_inclusion {A B S T p q W V : M.obj}
    (P : Signed M A S p) (Q : Signed M B T q) (sub : M.sub A B)
    (left : ∀ w, M.mem w W ↔ Code M S M.omega p w)
    (right : ∀ w, M.mem w V ↔ Code M T M.omega q w) :
    ∃ f, M.Map f W V ∧ M.InjOn f W ∧
      (∀ w, M.mem w W → M.app f w = w) ∧
      ∀ l n u, NormalScan M W p l n u → NormalScan M V q l n u := by
  have inc : M.sub W V :=
    fun w hw => (right _).mpr (signed_subword P Q sub ((left _).mp hw))
  obtain ⟨f,rel⟩ := M.relate W V (M.env W) (fun s => s 0 = s 1) (by sets16410)
  obtain ⟨F,fr⟩ := Rel.map rel (fun x hx => ⟨x,inc _ hx,rfl,fun _ _ e => e.symm⟩)
  have fr : ∀ w, M.mem w W → M.app f w = w := fun w hw => (fr w hw).symm
  refine ⟨f,F,fun x y hx hy e => (fr x hx).symm.trans (e.trans (fr y hy)),fr,?_⟩
  intro l n u run
  refine ⟨widen run.map inc,run.start,fun i hi => ?_⟩
  rcases run.read i hi with ⟨h,a,e,step⟩|⟨h,e⟩
  · exact .inl ⟨h,a,e,signed_substep P Q sub ((left _).mp (run.map.2 _ hi).1) step⟩
  · exact .inr ⟨h,e⟩

end IU16410.FreeWord
