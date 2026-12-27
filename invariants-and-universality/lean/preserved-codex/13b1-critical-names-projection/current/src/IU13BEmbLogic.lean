import IU13BEmbAtoms

/-! Internal closure under Boolean operations and projection gives
transfer of the corresponding ordinary membership formulas. -/
namespace IU13B1.Large.Emb
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {X Y n U V D E A B : M.obj} {P Q : Pred M}

theorem difference (M : ZFCModel.{u}) (U D : M.obj) : ∃ L, minus M U D L :=
  M.cut U (M.env D) (fun s => ¬M.mem (s 0) (s 1)) (by int16410)

theorem intersection (M : ZFCModel.{u}) (D E : M.obj) : ∃ L, meet M D E L :=
  M.cut D (M.env E) (fun s => M.mem (s 0) (s 1)) (by int16410)

theorem Represents.neg (p : Represents M n X U D P) (d : minus M U D A) :
    Represents M n X U A (fun Z v => ¬P Z v) := by
  refine ⟨fun s m => ((d s).mp m).1,fun s hs v hv => ?_⟩
  rw [d,and_iff_right hs,p.2 s hs v hv]

theorem Represents.and (p : Represents M n X U D P) (q : Represents M n X U E Q)
    (d : meet M D E A) : Represents M n X U A (fun Z v => P Z v ∧ Q Z v) := by
  refine ⟨fun s m => p.1 s ((d s).mp m).1,fun s hs v hv => ?_⟩
  rw [d,p.2 s hs v hv,q.2 s hs v hv]

theorem Adm.neg (p : Adm M P) : Adm M (fun Z v => ¬P Z v) := by
  obtain ⟨w,l⟩ := p
  refine ⟨w,fun r k X Y U V cu cv => ?_⟩
  obtain ⟨D,E,d,e,h⟩ := l r k X Y U V cu cv
  obtain ⟨A,a⟩ := difference M U D
  obtain ⟨B,b⟩ := difference M V E
  exact ⟨A,B,d.neg a,e.neg b,fun H v => v.neg _ _ (h H v) _ _ a b⟩

theorem Adm.and (p : Adm M P) (q : Adm M Q) :
    Adm M (fun Z v => P Z v ∧ Q Z v) := by
  obtain ⟨w,l⟩ := p
  obtain ⟨f,u⟩ := q
  refine ⟨max w f,fun r k X Y U V cu cv => ?_⟩
  obtain ⟨D,E,d,e,h⟩ := l r (by omega) X Y U V cu cv
  obtain ⟨A,B,a,b,g⟩ := u r (by omega) X Y U V cu cv
  obtain ⟨L,m⟩ := intersection M D A
  obtain ⟨R,z⟩ := intersection M E B
  exact ⟨L,R,d.and a m,e.and b z,fun H v => v.conj _ _ _ _ (h H v) (g H v) _ _ m z⟩

theorem Adm.imp (p : Adm M P) (q : Adm M Q) :
    Adm M (fun Z v => P Z v → Q Z v) :=
  (p.and q.neg).neg.congr fun _ _ => by simp

theorem Adm.or (p : Adm M P) (q : Adm M Q) :
    Adm M (fun Z v => P Z v ∨ Q Z v) :=
  (p.neg.imp q).congr fun _ _ => by
    exact ⟨fun h => (Classical.em _).elim Or.inl (fun e => Or.inr (h e)),
      fun h e => h.resolve_left e⟩

theorem Adm.iff (p : Adm M P) (q : Adm M Q) :
    Adm M (fun Z v => P Z v ↔ Q Z v) :=
  ((p.imp q).and (q.imp p)).congr fun _ _ => ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

theorem projection (u : codes M n X U) (d : Represents M n X U D P)
    (i : M.obj) : ∃ L, project M n X D i L := by
  obtain ⟨L,l⟩ := M.cut U (push D (push n (M.env i)))
    (fun s => ∃ t, M.mem t (s 1) ∧ ∀ h, M.mem h (s 2) → h ≠ s 3 →
       ∃ z, M.atPair (s 0) h z ∧ M.atPair t h z) (by int16410)
  change ∀ s, M.mem s L ↔ M.mem s U ∧
    ∃ t, M.mem t D ∧ ∀ h, M.mem h n → h ≠ i → ∃ z, M.atPair s h z ∧ M.atPair t h z at l
  refine ⟨L,fun s => (l s).trans ?_⟩
  constructor
  · rintro ⟨su,t,td,e⟩
    have a := (u s).mp su
    have b := (u t).mp (d.1 _ td)
    refine ⟨t,td,a,b,fun h hn ne => ?_⟩
    obtain ⟨_,x,y⟩ := e h hn ne
    exact (map_at a x).trans (map_at b y).symm
  · rintro ⟨t,td,a,b,e⟩
    refine ⟨(u _).mpr a,t,td,fun h hn ne => ⟨_,(a.2 _ hn).2,?_⟩⟩
    rw [e _ hn ne]
    exact (b.2 _ hn).2

theorem Represents.some (d : Represents M n X U D P) (u : codes M n X U)
    {i : Nat} (hi : M.mem (num M i) n) (l : project M n X D (num M i) A) :
    Represents M n X U A (fun Z v => ∃ z, M.mem z Z ∧ P Z (Function.update v i z)) := by
  refine ⟨fun s m => ?_,fun s hs v hv => ?_⟩
  · obtain ⟨_,_,a,_⟩ := (l s).mp m
    exact (u s).mpr a
  rw [l]
  constructor
  · rintro ⟨t,td,_,mt,e⟩
    refine ⟨_,(mt.2 _ hi).1,(d.2 t ((u t).mpr mt) _ ?_).mp td⟩
    intro r kr
    by_cases a : r = i
    · subst r
      rw [Function.update_self]
    rw [Function.update_of_ne a,← e _ kr (num_ne M a),hv _ kr]
  · rintro ⟨z,mz,p⟩
    have a := (u s).mp hs
    obtain ⟨t,b,k,e⟩ := change_at (a := num M i) a mz
    refine ⟨t,(d.2 t ((u t).mpr b) _ ?_).mpr p,a,b,k⟩
    intro r kr
    by_cases w : r = i
    · subst r
      rw [Function.update_self,e hi]
    rw [Function.update_of_ne w,← k _ kr (num_ne M w),hv _ kr]

theorem Adm.some (p : Adm M P) (i : Nat) :
    Adm M (fun Z v => ∃ z, M.mem z Z ∧ P Z (Function.update v i z)) := by
  obtain ⟨w,l⟩ := p
  refine ⟨max w (i+1),fun r k X Y U V cu cv => ?_⟩
  have hi := num_lt M (show i < r by omega)
  obtain ⟨D,E,d,e,h⟩ := l r (by omega) X Y U V cu cv
  obtain ⟨A,a⟩ := projection cu d (num M i)
  obtain ⟨B,b⟩ := projection cv e (num M i)
  exact ⟨A,B,d.some cu hi a,e.some cv hi b,fun H v => v.some _ hi _ _ (h H v) _ _ a b⟩

theorem Adm.all (p : Adm M P) (i : Nat) :
    Adm M (fun Z v => ∀ z, M.mem z Z → P Z (Function.update v i z)) :=
  (p.neg.some i).neg.congr fun _ _ => by simp

end IU13B1.Large.Emb
