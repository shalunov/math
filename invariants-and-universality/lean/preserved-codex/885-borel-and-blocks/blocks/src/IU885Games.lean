import IU885Language
import IU822Games
import IU822Arithmetic

/-! Shift between full-history internal games. The proof identifies
both definitions of parity on every natural number of the structure. -/

namespace InvariantsUniversality.Internal884.Q885.Transfer
open ZF InvariantsUniversality.Internal884.Bind
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {a b c n i t x y z s h f g A : M}

theorem omega822 : IU822Internal.omega (ωₘ : M) :=
  IU851.Join.sameOmega (model M)

theorem nat822 : IU822Internal.nat n ↔ n ∈ₘ ωₘ := (omega822.mem_iff n).symm

omit [ZF M] in
theorem app822 : IU822Internal.app f x y ↔ edge f x y :=
  ⟨fun ⟨p,k,v⟩ => ⟨p,v,k⟩,fun ⟨p,v,k⟩ => ⟨p,k,v⟩⟩

theorem graph822 : IU822Internal.graph f a b ↔ MapOn f a b := by
  constructor
  · rintro ⟨u,v⟩
    refine ⟨u,fun i h => ?_,fun i j k p q => ?_⟩
    · obtain ⟨y,e,_⟩ := v i h
      exact ⟨y,app822.mp e⟩
    · obtain ⟨_,_,hi,_,l⟩ := u _ (edge_iff.mp p)
      obtain ⟨rfl,_⟩ := op_inj (op_spec.mp l)
      exact (v _ hi).unique (app822.mpr p) (app822.mpr q)
  · intro u
    refine ⟨u.1,fun i h => ?_⟩
    obtain ⟨y,e⟩ := u.2.1 i h
    exact ⟨y,app822.mpr e,fun _ p => u.2.2 _ _ _ (app822.mp p) e⟩

theorem baire822 : IU822Internal.baire z ↔ MapOn z ωₘ ωₘ := by
  refine ⟨?_,fun h => ⟨_,omega822,graph822.mpr h⟩⟩
  rintro ⟨_,w,g⟩
  obtain rfl := IU822Internal.zf_omega_unique (zf822 M) w omega822
  exact graph822.mp g

theorem plus822 (a b : Index M) :
    IU822Internal.add a.v b.v (IU823FO.plus a b).v := by
  obtain ⟨f,u⟩ := IU823FO.graph_exists (t:=IU823FO.plus a)
    ((IU823FO.Num.const a).add (IU823FO.Num.norm (IU823FO.V.root _)))
  have g := graphMap u
  have sub := nat_sub _ (next_nat b.ok)
  obtain ⟨p,j,e⟩ := graph_of (a:=succ b.v) (b:=ωₘ) (edge f) (by iu884_formula)
    (by
      intro x hx
      obtain ⟨y,v⟩ := g.2.1 _ (sub _ hx)
      exact ⟨y,(g.val v).2,v⟩) (fun _ _ => g.2.2 _)
  have l (i : Index M) (hi : i.v ∈ₘ succ b.v) : IU822Internal.app p i.v (IU823FO.plus a i).v :=
    app822.mpr ((e _ _).mpr ⟨hi,edge_iff.mpr ((u _).mpr ⟨i,rfl⟩)⟩)
  have k : ∅ₘ ∈ₘ succ b.v := by
    rcases nat_compare _ (zero_nat (M:=M)) _ b.ok with h|h|h
    · exact (mem_succ _ _).mpr (.inl h)
    · exact (mem_succ _ _).mpr (.inr h)
    · exact (zero _ h).elim
  have z := l 0 k
  rw [IU823FO.p0] at z
  refine ⟨_,_,_,p,omega822,a.ok,b.ok,(IU823FO.plus a b).ok,mem_succ _,zero,
    graph822.mpr j,z,l _ (successor_mem _),fun i hi => ?_⟩
  let m : Index M := ⟨i,nat_sub _ b.ok _ hi⟩
  have j' := l (IU823FO.S m) ((mem_succ _ _).mpr (by
    rcases nat_compare _ (next_nat m.ok) _ b.ok with h|h|h
    · exact .inl h
    · exact .inr h
    · exact (mem_irrefl b.v (nat_succ_le b.v b.ok i hi _ h)).elim))
  rw [IU823FO.ps] at j'
  exact ⟨_,_,_,mem_succ i,l m ((mem_succ _ _).mpr (.inl hi)),j',mem_succ _⟩

theorem strategy822 (h : Strategy s) : IU822Internal.strategy s := by
  obtain ⟨D,e⟩ := separation (power (prod ωₘ ωₘ)) History (M:=M) (by iu884_formula)
  have eq (x : M) : x ∈ₘ D ↔ History x := by
    rw [e]
    apply and_iff_right_of_imp
    rintro ⟨n,j,g⟩
    apply power_spec.mpr
    intro p hp
    obtain ⟨i,y,u,v,l⟩ := g.1 p hp
    exact (prod_spec _ _ _).mpr ⟨_,_,nat_sub _ j _ u,v,l⟩
  refine ⟨_,D,omega822,fun x => (eq _).trans ?_,graph822.mpr ⟨?_,?_,h.2.2⟩⟩
  · constructor
    · rintro ⟨n,v,g⟩
      exact ⟨n,_,omega822,v,graph822.mpr g⟩
    rintro ⟨n,u,w,v,g⟩
    have l : u = ωₘ := IU822Internal.zf_omega_unique (zf822 M) w omega822
    subst u
    exact ⟨_,v,graph822.mp g⟩
  · intro p hp
    obtain ⟨_,_,u,k,l⟩ := h.1 _ hp
    exact ⟨_,_,(eq _).mpr u,k,l⟩
  · exact fun _ t => h.2.1 _ ((eq _).mp t)

theorem prefix_answer (g : MapOn h n ωₘ) (sub : Sub h z) (u : Strategy s) (e : edge s h x)
    (v : IU822Internal.prefixOf z t n) (p : IU822Internal.app s t y)
    (l : IU822Internal.app z n y) : edge z n x := by
  obtain ⟨⟨w,a,_,b⟩,j⟩ := v
  have k : w = ωₘ := IU822Internal.zf_omega_unique (zf822 M) a omega822
  subst w
  have eq := Machine.graph_same g (graph822.mp b) (fun i m d => app822.mp
    ((j i (g.val d).1 m).mpr (app822.mpr (Machine.larger sub d))))
  subst t
  obtain rfl := u.2.2 _ _ _ e (app822.mp p)
  exact app822.mp l

theorem play_first (u : Strategy s) (v : IU822Internal.followsI z s) : Follows True s z := by
  intro n hn k h x g d e
  let j : Index M := ⟨n,hn⟩
  have t := (parity_test j).mp (k.mpr trivial)
  rcases IU823FO.parity j with ⟨i,f|f⟩
  · obtain ⟨m,w,y,o,p,a,l⟩ := v _ (nat822.mpr i.ok)
    have eq : m = n := (IU822Internal.zf_add_unique (zf822 M) o (plus822 i i)).trans
      (congrArg IU823FO.N.v f.symm)
    subst m
    exact prefix_answer g d u e p a l
  · rw [f,IU823FO.div_odd,IU823FO.hi_cp] at t
    exact (IU823FO.nz t).elim

theorem play_second (u : Strategy s) (v : IU822Internal.followsII z s) : Follows False s z := by
  intro n hn k h x g d e
  let j : Index M := ⟨n,hn⟩
  have t := mt (parity_test j).mpr k.mp
  rcases IU823FO.parity j with ⟨i,f|f⟩
  · rw [f,IU823FO.div_even,IU823FO.hi_cp] at t
    exact (t rfl).elim
  · obtain ⟨m,m',w,y,o,r,p,a,l⟩ := v _ (nat822.mpr i.ok)
    have q := IU822Internal.zf_add_unique (zf822 M) o (plus822 i i)
    have eq : m' = n := (succ_eq r).trans
      ((congrArg succ q).trans (congrArg IU823FO.N.v f.symm))
    subst m'
    exact prefix_answer g d u e p a l

theorem ad822 (ad : AD M) : IU822Internal.internalAD M := by
  intro P t
  rcases ad P (fun _ h => baire822.mp (t _ h)) with ⟨s,h,a⟩|⟨s,h,a⟩
  · exact ⟨s,strategy822 h,.inl fun r hr v => (a _ (baire822.mp hr) (play_first h v)).mpr trivial⟩
  · exact ⟨s,strategy822 h,.inr fun r hr v => (a _ (baire822.mp hr) (play_second h v)).mp⟩

end InvariantsUniversality.Internal884.Q885.Transfer
