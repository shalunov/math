import Core16411

/-! Internally generated bases. The induction is over definable families
and so also handles nonstandard finite intersections. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace IU16411.Top
open IU16410 ZFCModel
universe u
variable {M : ZFCModel.{u}} {X S B t : M.obj}

structure Base (M : ZFCModel.{u}) (X S B : M.obj) : Prop where
  subs : ∀ U, M.mem U B → M.sub U X
  full : M.mem X B
  basic : M.sub S B
  inter : Closed M B
  least : ∀ C, M.mem X C → M.sub S C → Closed M C → M.sub B C

theorem generate (h : ∀ U, M.mem U S → M.sub U X) : ∃ B, Base M X S B := by
  obtain ⟨B,b⟩ := M.cut (M.power X) (push X (M.env S))
    (fun s => ∀ T, M.mem (s 1) T → M.sub (s 2) T → Closed M T → M.mem (s 0) T)
    (by unfold Closed Meet; sets16410)
  have iffB (U) : M.mem U B ↔ M.sub U X ∧
      ∀ T, M.mem X T → M.sub S T → Closed M T → M.mem U T :=
    (b U).trans (and_congr_left' (M.laws.power_spec X U))
  refine ⟨B,fun _ u => ((iffB _).mp u).1,(iffB _).mpr ⟨fun _ u => u,fun _ v _ _ => v⟩,
    fun U u => (iffB _).mpr ⟨h U u,fun _ _ s _ => s _ u⟩,?_,
    fun C c s cl _ u => ((iffB _).mp u).2 C c s cl⟩
  intro U V W u v w
  exact (iffB _).mpr ⟨fun x hx => ((iffB _).mp u).1 _ ((w x).mp hx).1,
    fun T t s cl => cl _ _ _ (((iffB _).mp u).2 T t s cl) (((iffB _).mp v).2 T t s cl) w⟩

theorem Base.ind (b : Base M X S B) {P : M.obj → Prop} {C : M.obj}
    (d : ∀ U, M.mem U C ↔ M.mem U B ∧ P U)
    (full : P X) (basic : ∀ U, M.mem U S → P U)
    (inter : ∀ U V W, M.mem U B → M.mem V B → Meet M U V W → P U → P V → P W) :
    ∀ U, M.mem U B → P U := by
  have sub : M.sub B C := by
    apply b.least C ((d X).mpr ⟨b.full,full⟩) (fun U u => (d U).mpr ⟨b.basic _ u,basic U u⟩)
    intro U V W h k w
    obtain ⟨u,p⟩ := (d U).mp h
    obtain ⟨v,q⟩ := (d V).mp k
    exact (d W).mpr ⟨b.inter _ _ _ u v w,inter U V W u v w p q⟩
  exact fun U u => ((d U).mp (sub _ u)).2

def Span (M : ZFCModel.{u}) (X B t : M.obj) := ∀ U, M.mem U t ↔ M.sub U X ∧
  ∀ x, M.mem x U → ∃ V, M.mem V B ∧ M.mem x V ∧ M.sub V U

theorem span (M : ZFCModel.{u}) (X B : M.obj) : ∃ t, Span M X B t := by
  obtain ⟨t,h⟩ := M.cut (M.power X) (M.env B)
    (fun s => ∀ x, M.mem x (s 0) → ∃ V, M.mem V (s 1) ∧ M.mem x V ∧ M.sub V (s 0))
    (by sets16410)
  exact ⟨t,fun U => (h U).trans (and_congr_left' (M.laws.power_spec X U))⟩

theorem Span.opened (h : Span M X B t) (b : Base M X S B) : M.sub B t :=
  fun U u => (h U).mpr ⟨b.subs U u,fun _ e => ⟨U,u,e,fun _ a => a⟩⟩

theorem Span.closed (h : Span M X B t) (b : Base M X S B) : Closed M t := by
  intro U V W u v w
  refine (h W).mpr ⟨fun x e => ((h U).mp u).1 _ ((w x).mp e).1,?_⟩
  intro x e
  obtain ⟨U',p,a,i⟩ := ((h U).mp u).2 x ((w x).mp e).1
  obtain ⟨V',q,d,j⟩ := ((h V).mp v).2 x ((w x).mp e).2
  obtain ⟨Z,z⟩ := meet M U' V'
  exact ⟨Z,b.inter _ _ _ p q z,(z x).mpr ⟨a,d⟩,
    fun y f => (w y).mpr ⟨i _ ((z y).mp f).1,j _ ((z y).mp f).2⟩⟩

theorem Span.unions (h : Span M X B t) (F) (u : M.sub F t) : M.mem (M.sUnion F) t := by
  apply (h _).mpr
  constructor
  · intro x e
    obtain ⟨U,v,w⟩ := (M.laws.union_spec _ _).mp e
    exact ((h U).mp (u _ v)).1 x w
  · intro x e
    obtain ⟨U,v,w⟩ := (M.laws.union_spec _ _).mp e
    obtain ⟨V,a,d,i⟩ := ((h U).mp (u _ v)).2 x w
    exact ⟨V,a,d,fun y f => (M.laws.union_spec _ _).mpr ⟨U,v,i _ f⟩⟩

def Cap (M : ZFCModel.{u}) (X F U : M.obj) :=
  ∀ x, M.mem x U ↔ M.mem x X ∧ ∀ V, M.mem V F → M.mem x V

theorem Base.small (b : Base M X S B) (le : M.AtMost S M.K) (gch : M.GCH) :
    M.AtMost B M.K := by
  obtain ⟨D,d⟩ := M.cut (M.power S) (M.env M.omega)
    (fun s => ∃ n, M.mem n (s 1) ∧ M.Equinum (s 0) n) (by sets16410)
  have hd (F) : M.mem F D ↔ M.sub F S ∧ FiniteSet M F :=
    (d F).trans (and_congr_left' (M.laws.power_spec S F))
  have low : M.AtMost D M.K := by
    apply countable_family M.laws.K_spec.1 (M.ground_sequences gch) le
    intro F f
    obtain ⟨s,n,hn,e⟩ := (hd _).mp f
    exact ⟨s,ZFCModel.trans (small_of_equinum e) (sub_bound (M.omega_ord.1 _ hn))⟩
  obtain ⟨C,c⟩ := M.cut B (push D (M.env X))
    (fun s => ∃ F, M.mem F (s 1) ∧ Cap M (s 2) F (s 0)) (by unfold Cap; sets16410)
  have all (U) (u : M.mem U B) : ∃ F, M.mem F D ∧ Cap M X F U := by
    refine b.ind (P := fun U => ∃ F, M.mem F D ∧ Cap M X F U) c ?_ ?_ ?_ U u
    · have fin := finite_of_le (M.refl_bound M.empty) M.laws.infinity.1.1
      exact ⟨M.empty,(hd _).mpr ⟨empty_sub M _,fin⟩,fun _ => ⟨fun e =>
        ⟨e,fun _ h => (M.laws.empty_spec _ h).elim⟩,And.left⟩⟩
    · intro V v
      have fin := finite_of_le (M.refl_bound M.empty) M.laws.infinity.1.1
      have one (x) : M.mem x (M.adjoin M.empty V) ↔ x = V :=
        (M.adjoin_iff _ _ _).trans ⟨fun e => e.elim (fun h => (M.laws.empty_spec _ h).elim) id,.inr⟩
      exact ⟨_,(hd _).mpr ⟨fun _ h => ((one _).mp h).symm ▸ v,finite_adjoin fin (M.laws.empty_spec V)⟩,
        fun x => ⟨fun h => ⟨b.subs _ (b.basic _ v) _ h,fun _ e => ((one _).mp e).symm ▸ h⟩,
          fun h => h.2 _ ((one V).mpr rfl)⟩⟩
    · rintro A E W _ _ w ⟨F,f,a⟩ ⟨J,j,e⟩
      obtain ⟨sf,ff⟩ := (hd F).mp f
      obtain ⟨sj,fj⟩ := (hd J).mp j
      have mem (z) : M.mem z (M.sUnion (M.pair F J)) ↔ M.mem z F ∨ M.mem z J := by
        rw [M.laws.union_spec]
        constructor
        · rintro ⟨V,h,p⟩
          rcases (M.laws.pair_spec _ _ _).mp h with rfl|rfl
          · exact .inl p
          · exact .inr p
        · exact fun h => h.elim (fun p => ⟨_,(M.laws.pair_spec _ _ _).mpr (.inl rfl),p⟩)
            (fun p => ⟨_,(M.laws.pair_spec _ _ _).mpr (.inr rfl),p⟩)
      refine ⟨_,(hd _).mpr ⟨fun _ p => ((mem _).mp p).elim (sf _) (sj _),finite_union ff fj⟩,?_⟩
      intro x
      rw [w x,a x,e x]
      exact ⟨fun h => ⟨h.1.1,fun _ p => ((mem _).mp p).elim (h.1.2 _) (h.2.2 _)⟩,
        fun h => ⟨⟨h.1,fun _ p => h.2 _ ((mem _).mpr (.inl p))⟩,
          h.1,fun _ p => h.2 _ ((mem _).mpr (.inr p))⟩⟩
  obtain ⟨r,hr⟩ := M.relate B D (M.env X)
    (fun s => Cap M (s 2) (s 1) (s 0)) (by unfold Cap; sets16410)
  change M.Rel B D r (fun U F => Cap M X F U) at hr
  exact ZFCModel.trans (disjoint_codes hr all (fun U V _ _ _ _ u v =>
    M.laws.ext U V fun x => (u x).trans (v x).symm)) low

end IU16411.Top
