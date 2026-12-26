import IU884InternalMachine

/-!
# Internal §8.8.4. Local Borel readout estimates for the packed relation

All open budgets, subcylinders, node assignments and sequences are
internal. The analysis works in ZF on the code trees used by Readout.
The threshold estimate uses the actual 64-move graph. EnergyRegularity
is proved. The sole unproved input of whole_of_selector is the original
MeasureSelector for this exact membership structure.
-/

/-! ## Lower -/

namespace InvariantsUniversality.Internal884.Pieces
open ZF Column Walsh
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section
variable {n m i j k A B C D L W S T U V X Y P N a b c d e f g h x y z r s J u v w t p o R E F G Z H I q l K O : M}


theorem plus_one (i W : M) : Embeds (prod (succ i) W) (tagged (prod i W) W) := by
  let Q := fun x y => (x ∈ₘ prod i W ∧ IsOP ∅ₘ x y) ∨ (∃ a, IsOP i a x ∧ IsOP (num 1) a y)
  have t (x : M) (hx : x ∈ₘ prod (succ i) W) : ∃ y, y ∈ₘ tagged (prod i W) W ∧ Q x y := by
    obtain ⟨_,_,a,b,rfl⟩ := prod_elim hx
    rcases (mem_succ _ _).mp a with l|rfl
    · exact ⟨_,left_tag.mpr (op_mem.mpr ⟨l,b⟩),.inl ⟨op_mem.mpr ⟨l,b⟩,op_spec.mpr rfl⟩⟩
    · exact ⟨_,tag_right.mpr b,.inr ⟨_,op_spec.mpr rfl,op_spec.mpr rfl⟩⟩
  have no (x y : M) (a : x ∈ₘ prod i W) (b : IsOP i y x) : False := by
    rw [op_spec.mp b] at a
    exact mem_irrefl i (op_mem.mp a).1
  have u (x : M) (_ : x ∈ₘ prod (succ i) W) (y z : M) (l : Q x y) (r : Q x z) : y = z := by
    rcases l with ⟨p,a⟩|⟨_,p,a⟩ <;> rcases r with ⟨q,b⟩|⟨_,q,b⟩
    · exact (op_spec.mp a).trans (op_spec.mp b).symm
    · exact (no _ _ p q).elim
    · exact (no _ _ q p).elim
    · obtain rfl := (op_inj ((op_spec.mp p).symm.trans (op_spec.mp q))).2
      exact (op_spec.mp a).trans (op_spec.mp b).symm
  obtain ⟨_,m,e⟩ := graph_of Q (by iu884_formula) t u
  refine ⟨_,m,?_⟩
  intro x y z p q
  rcases ((e _ _).mp p).2 with ⟨_,a⟩|⟨_,l,a⟩ <;> rcases ((e _ _).mp q).2 with ⟨_,b⟩|⟨_,r,b⟩
    <;> have h := (op_spec.mp a).symm.trans (op_spec.mp b)
  · exact (op_inj h).2
  · exact (tag_ne h).elim
  · exact (tag_ne h.symm).elim
  · obtain rfl := (op_inj h).2
    exact (op_spec.mp l).trans (op_spec.mp r).symm

def Lower (U d i : M) := ∃ n D W X Y, n ∈ₘ ωₘ ∧ (∀ x, x ∈ₘ W ↔ Sub x n) ∧
  Sub D W ∧ (∀ x, x ∈ₘ D → Forced n x U) ∧ IsProd i W X ∧ IsProd d D Y ∧ Embeds X Y

theorem lower_iff : Lower U d i ↔ ∃ n D, n ∈ₘ ωₘ ∧ Sub D (power n) ∧
    (∀ x, x ∈ₘ D → Forced n x U) ∧ Embeds (prod i (power n)) (prod d D) := by
  constructor
  · rintro ⟨n,D,W,X,Y,hn,h,s,t,u,v,e⟩
    have eq : W = power n := ZF.ext fun x => (h x).trans power_spec.symm
    subst W
    have e1 : X = prod i (power n) := ZF.ext fun x => (u x).trans (prod_spec _ _ _).symm
    have e2 : Y = prod d D := ZF.ext fun x => (v x).trans (prod_spec _ _ _).symm
    rw [e1,e2] at e
    exact ⟨_,_,hn,s,t,e⟩
  · rintro ⟨_,_,t,s,h,e⟩
    exact ⟨_,_,_,_,_,t,fun _ => power_spec,s,h,prod_spec _ _,prod_spec _ _,e⟩

theorem lower_pad (h : Sub n m) (a : Sub A (power n)) (b : ∀ x, x ∈ₘ A → Forced n x U)
    (c : Embeds (prod i (power n)) (prod d A)) :
    ∃ D, Sub D (power m) ∧ (∀ x, x ∈ₘ D → Forced n x U) ∧ Embeds (prod i (power m)) (prod d D) := by
  obtain ⟨C,r⟩ := separation m (fun j => ¬j ∈ₘ n) (by iu884_formula)
  obtain ⟨g,w,e⟩ := word_product h r
  have s : Sub (prod A (power C)) (prod (power n) (power C)) := by
    intro x hx
    obtain ⟨_,_,t,u,rfl⟩ := prod_elim hx
    exact op_mem.mpr ⟨a _ t,u⟩
  obtain ⟨D,l,t⟩ := w.inj.image s
  obtain ⟨_,v⟩ := w.inj.restrict s t
  refine ⟨D,l,?_,((self_emb _).mul w.emb_rev).trans ((group_prod _ _ _).trans
    ((c.mul (self_emb _)).trans ((ungroup_prod _ _ _).trans ((self_emb _).mul v.emb))))⟩
  intro x hx y hy k
  obtain ⟨_,u,f⟩ := (t _).mp hx
  obtain ⟨_,_,o,p,rfl⟩ := prod_elim u
  obtain ⟨_,_,z,q⟩ := e _ _ f
  obtain ⟨rfl,rfl⟩ := op_inj (op_spec.mp z)
  have rt := (union_restriction r (power_spec.mp (a _ o)) (power_spec.mp p) q).1
  exact b _ o _ hy (fun j hj => ((rt j).trans (and_iff_left hj)).trans (k j hj))
end
end InvariantsUniversality.Internal884.Pieces

/-! ## Cut -/

namespace InvariantsUniversality.Internal884.Pieces
open ZF Column Walsh
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section
variable {n m i j k A B C D L W S T U V X Y P N a b c d e f g h x y z r s J u v w t p o R E F G Z H I q l K O : M}

def Hole (U n V : M) := ∀ x, x ∈ₘ V ↔ x ∈ₘ U ∧ ¬Forced n x U

theorem hole_open (u : OpenBits ωₘ U) (hn : n ∈ₘ ωₘ) (e : Hole U n V) : OpenBits ωₘ V := by
  apply prefix_open_iff.mpr
  refine ⟨fun x hx => u.1 _ ((e _).mp hx).1,?_⟩
  intro x hx
  obtain ⟨p,q⟩ := (e _).mp hx
  obtain ⟨i,hi,t⟩ := u.prefix p
  obtain ⟨j,hj,l,r⟩ := common_bound hn hi
  refine ⟨_,hj,?_⟩
  intro y hy a
  exact (e _).mpr ⟨t y hy (a.mono r),fun f =>
    q fun z hz b => f z hz ((a.mono l).symm.trans b)⟩

theorem hole_large (hd : d ∈ₘ ωₘ) (q : ¬OpenBound ωₘ V (num 1) d) :
    ∃ n D, n ∈ₘ ωₘ ∧ Sub D (power n) ∧
      (∀ x, x ∈ₘ D → Forced n x V) ∧ Embeds (power n) (prod d D) := by
  by_contra h
  apply q
  apply (forced_iff hd).mpr
  intro n hn
  obtain ⟨D,s⟩ := separation (power n) (fun x => Forced n x V) (by iu884_formula)
  refine ⟨D,s,?_⟩
  rcases compare_finite (k_nat _ hn).power (prod d D) with t|t
  · exact (h ⟨n,D,hn,fun _ b => ((s _).mp b).1,fun _ b => ((s _).mp b).2,t⟩).elim
  · exact t.trans (product_row _ _ _ (num_lt (by decide : 0 < 1)))

theorem lower_step (hd : d ∈ₘ ωₘ) (l : Lower U d i)
    (p : ∀ n, n ∈ₘ ωₘ → ∀ V, Hole U n V → ¬ OpenBound ωₘ V (num 1) d) :
    Lower U d (succ i) := by
  obtain ⟨n,A,hn,a,b,c⟩ := lower_iff.mp l
  obtain ⟨V,e⟩ := separation U (fun x => ¬Forced n x U) (by iu884_formula)
  obtain ⟨m,D,hm,f,g,j⟩ := hole_large hd (p _ hn _ e)
  obtain ⟨k,hk,v,w⟩ := common_bound hn hm
  obtain ⟨P,r,s,t⟩ := lower_pad v a b c
  obtain ⟨Q,r',s',t'⟩ := lower_pad (i:=num 1) w f g ((unit_left _).trans j)
  obtain ⟨X,x⟩ := separation (power k) (fun y => y ∈ₘ P ∨ y ∈ₘ Q) (by iu884_formula)
  have y : DisjointSum X P Q := by
    refine ⟨fun y => (x _).trans (and_iff_right_of_imp (fun h => h.elim (r _) (r' _))),?_⟩
    intro y z o
    have u := s' y o y (sub_trans (power_spec.mp (r' _ o)) (nat_sub _ hk)) (fun _ _ => Iff.rfl)
    exact ((e y).mp u).2 (s _ z)
  obtain ⟨_,h⟩ := sum_eq y
  obtain ⟨_,p⟩ := distribute d P Q
  refine lower_iff.mpr ⟨k,X,hk,fun _ v => ((x _).mp v).1,?_,(plus_one _ _).trans
    ((add_le t ((product_row _ _ _ (num_lt (by decide : 0 < 1))).trans t')).trans
      (p.emb_rev.trans ((self_emb _).mul h.emb)))⟩
  intro y hy z hz ag
  rcases ((x _).mp hy).2 with a|a
  · exact s _ a _ hz (ag.mono v)
  · exact ((e _).mp (s' _ a _ hz (ag.mono w))).1

theorem lower_impossible (hd : d ∈ₘ ωₘ) : ¬Lower U d (succ d) := by
  intro l
  obtain ⟨n,D,hn,s,_,e⟩ := lower_iff.mp l
  have k : Sub (prod d (power n)) (prod (succ d) (power n)) := by
    intro x hx
    obtain ⟨_,_,t,u,rfl⟩ := prod_elim hx
    exact op_mem.mpr ⟨(mem_succ _ _).mpr (.inl t),u⟩
  have q := onto_subset ((k_nat _ (next_nat hd)).product (k_nat _ hn).power) k
    (e.trans ((self_emb _).mul (sub_emb s)))
  have t : op d ∅ₘ ∈ₘ prod (succ d) (power n) :=
    op_mem.mpr ⟨successor_mem _,power_spec.mpr (empty_sub _)⟩
  rw [q] at t
  exact mem_irrefl d (op_mem.mp t).1

def Cut (U d n : M) := ∃ V, Hole U n V ∧ InvariantsUniversality.Internal884.Budget V d
def LeastCut (U d n : M) := n ∈ₘ ωₘ ∧ Cut U d n ∧ ∀ j, j ∈ₘ n → ¬Cut U d j

theorem cut_exists (u : OpenBits ωₘ U) (hd : d ∈ₘ ωₘ) : ∃ n, LeastCut U d n := by
  obtain ⟨T,t⟩ := separation ωₘ (Cut U d) (by iu884_formula)
  have ne : T ≠ ∅ₘ := by
    intro z
    have r : ∀ i, i ∈ₘ ωₘ → Lower U d i := by
      refine omega_induction (Lower U d) (by iu884_formula) ?_ ?_
      · apply lower_iff.mpr
        exact ⟨∅ₘ,∅ₘ,zero_nat,empty_sub _,fun x h => (zero x h).elim,
          by rw [prod_empty]; exact emb_empty _⟩
      intro i _ b
      exact lower_step hd b fun n hn V v a =>
        zero _ (z ▸ ((t _).mpr ⟨hn,V,v,(budget_iff _ _).mpr ⟨hole_open u hn v,a⟩⟩))
    exact lower_impossible hd (r _ (next_nat hd))
  obtain ⟨n,e,h⟩ := foundation _ ne
  obtain ⟨a,b⟩ := (t _).mp e
  exact ⟨n,a,b,fun j hj c => h _ hj ((t _).mpr ⟨nat_sub _ a _ hj,c⟩)⟩

theorem cut_unique (u : LeastCut U d n) (v : LeastCut U d m) : n = m := by
  rcases nat_compare _ u.1 _ v.1 with a|a|a
  · exact (v.2.2 _ a u.2.1).elim
  · exact a
  · exact (u.2.2 _ a v.2.1).elim
end
end InvariantsUniversality.Internal884.Pieces

/-! ## Schedule -/

namespace InvariantsUniversality.Internal884.Pieces
open ZF Column Walsh
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section
variable {n m i j k A B C D L W S T U V X Y P N a b c d e f g h x y z r s J u v w t p o R E F G Z H I q l K O : M}

def Doubles (x y : M) := ∃ X, IsProd x (num 2) X ∧ Embeds X y
def NextCost (x y : M) := y ∈ₘ ωₘ ∧ Doubles x y ∧ ∀ u, u ∈ₘ y → ¬Doubles x u
def Schedule (k f : M) := MapOn f ωₘ ωₘ ∧ edge f ∅ₘ k ∧
  ∀ i x y, edge f i x → edge f (succ i) y → Embeds (prod x (num 2)) y

theorem schedule_exists (hk : k ∈ₘ ωₘ) : ∃ f, Schedule k f := by
  have total (x : M) (hx : x ∈ₘ ωₘ) : ∃ y, y ∈ₘ ωₘ ∧ NextCost x y := by
    obtain ⟨A,a⟩ := separation ωₘ (Doubles x) (by iu884_formula)
    obtain ⟨q,hq,_,e⟩ := twice_cost hx
    have ne : A ≠ ∅ₘ := fun z => zero _ (z ▸ ((a _).mpr ⟨hq,_,prod_spec _ _,e⟩))
    obtain ⟨y,p,b⟩ := foundation _ ne
    obtain ⟨u,v⟩ := (a _).mp p
    exact ⟨_,u,u,v,fun i hi s => b i hi ((a _).mpr ⟨nat_sub _ u _ hi,s⟩)⟩
  have uniq (x : M) (_ : x ∈ₘ ωₘ) (y z : M) (a : NextCost x y) (b : NextCost x z) : y = z := by
    rcases nat_compare _ a.1 _ b.1 with t|t|t
    · exact (b.2.2 _ t a.2.1).elim
    · exact t
    · exact (a.2.2 _ t b.2.1).elim
  obtain ⟨g,w,l⟩ := graph_of NextCost (by iu884_formula) total uniq
  obtain ⟨f,e⟩ := iter_exists hk w
  refine ⟨_,e.1,e.2.1,?_⟩
  intro i x y a b
  obtain ⟨z,p⟩ := w.2.1 _ (e.1.val a).2
  obtain rfl := e.1.2.2 _ _ _ b (e.next (e.1.val a).1 a p)
  obtain ⟨X,t,v⟩ := ((l _ _).mp p).2.2.1
  rw [show X = prod x (num 2) from ZF.ext fun _ => (t _).trans (prod_spec _ _ _).symm] at v
  exact v

def Costs (f r : M) := ∀ i, i ∈ₘ ωₘ → ∃ U d, edge f (succ i) d ∧
  InvariantsUniversality.Internal884.Budget U d ∧ ∀ x, x ∈ₘ U ↔ edge r i x
def Segment (r i n x : M) := ∃ j, j ∈ₘ n ∧ ¬j ∈ₘ i ∧ edge r j x
def Affordable (r f n i : M) := ∃ V d, edge f i d ∧
  InvariantsUniversality.Internal884.Budget V d ∧ ∀ x, x ∈ₘ V ↔ Segment r i n x

theorem empty_cost (d : M) : InvariantsUniversality.Internal884.Budget ∅ₘ d := by
  apply (budget_iff _ _).mpr
  refine ⟨⟨empty_sub _,fun x hx => (zero x hx).elim⟩,?_⟩
  intro B D b _ l v
  have z : D = ∅ₘ := no_empty fun x hx => by
    have s := power_spec.mp (l _ hx)
    exact (zero _ (v x (sub_trans s b) ⟨x,hx,fun i =>
      ⟨fun t => ⟨t,s i t⟩,And.left⟩⟩)).elim
  rw [z]
  have q : prod d (∅ₘ : M) = ∅ₘ := no_empty fun _ h => by
    obtain ⟨_,_,_,a,_⟩ := prod_elim h
    exact (zero _ a).elim
  rw [q]
  exact emb_empty _

theorem cheaper (a : OpenBits ωₘ U) (b : OpenBound ωₘ U (num 1) y)
    (c : OpenBits ωₘ V) (e : OpenBound ωₘ V (num 1) y) (hx : x ∈ₘ ωₘ) (hy : y ∈ₘ ωₘ)
    (t : Embeds (prod x (num 2)) y) :
    ∃ W, Cup U V W ∧ InvariantsUniversality.Internal884.Budget W x := by
  obtain ⟨W,w⟩ := separation (power ωₘ) (fun z => z ∈ₘ U ∨ z ∈ₘ V) (by iu884_formula)
  have s : Cup U V W := fun z => (w z).trans (and_iff_right_of_imp fun l => l.elim (a.1 _) (c.1 _))
  refine ⟨W,s,(budget_iff _ _).mpr ⟨prefix_open_iff.mpr ⟨fun _ l => ((w _).mp l).1,?_⟩,
    union_prefix hx hy t a c b e s⟩⟩
  intro z hz
  rcases (s _).mp hz with l|l
  · obtain ⟨_,h,k⟩ := a.prefix l
    exact ⟨_,h,fun _ e v => (s _).mpr (.inl (k _ e v))⟩
  · obtain ⟨_,h,k⟩ := c.prefix l
    exact ⟨_,h,fun _ e v => (s _).mpr (.inr (k _ e v))⟩

theorem previous (h : Schedule k f) (c : Costs f r) (hn : n ∈ₘ ωₘ)
    (hi : i ∈ₘ ωₘ) (p : Affordable r f n (succ i)) : Affordable r f n i := by
  obtain ⟨d,e⟩ := h.1.2.1 _ hi
  by_cases t : i ∈ₘ n
  · obtain ⟨U,q,a,b,s⟩ := c _ hi
    obtain ⟨V,y,u,v,w⟩ := p
    obtain rfl := h.1.2.2 _ _ _ a u
    obtain ⟨b',b⟩ := (budget_iff _ _).mp b
    obtain ⟨v',v⟩ := (budget_iff _ _).mp v
    obtain ⟨W,j,l⟩ := cheaper b' b v' v (h.1.val e).2 (h.1.val a).2 (h.2.2 _ _ _ e a)
    refine ⟨_,_,e,l,?_⟩
    intro z
    rw [j,s,w]
    constructor
    · rintro (m|⟨x,o,q,m⟩)
      · exact ⟨i,t,mem_irrefl _,m⟩
      · exact ⟨_,o,fun u => q ((mem_succ _ _).mpr (.inl u)),m⟩
    · rintro ⟨x,o,q,m⟩
      by_cases y : x = i
      · exact .inl (y ▸ m)
      exact .inr ⟨_,o,fun u => ((mem_succ _ _).mp u).elim q y,m⟩
  have l : Sub n i := by
    rcases nat_compare _ hn _ hi with o|o|o
    · exact nat_trans _ hi _ o
    · exact o ▸ sub_self _
    · exact (t o).elim
  exact ⟨_,_,e,empty_cost _,fun x => iff_of_false (zero _) (by
    rintro ⟨_,a,b,_⟩
    exact b (l _ a))⟩

theorem finite_cost (h : Schedule k f) (c : Costs f r) (hn : n ∈ₘ ωₘ) :
    ∃ V, InvariantsUniversality.Internal884.Budget V k ∧
      ∀ x, x ∈ₘ V ↔ ∃ j, j ∈ₘ n ∧ edge r j x := by
  have a : ∀ i, i ∈ₘ ωₘ → Affordable r f n i → Affordable r f n ∅ₘ := by
    refine omega_induction (fun i => Affordable r f n i → Affordable r f n ∅ₘ)
      (by iu884_formula) id ?_
    intro i hi ih q
    exact ih (previous h c hn hi q)
  obtain ⟨_,e⟩ := h.1.2.1 _ hn
  obtain ⟨V,_,z,b,l⟩ := a _ hn ⟨_,_,e,empty_cost _,fun _ => iff_of_false (zero _) (by
    rintro ⟨_,u,v,_⟩
    exact v u)⟩
  obtain rfl := h.1.2.2 _ _ _ z h.2.1
  refine ⟨V,b,fun x => (l _).trans ?_⟩
  exact exists_congr fun _ => and_congr_right fun _ => and_iff_right (zero _)
end
end InvariantsUniversality.Internal884.Pieces

/-! ## Countable -/

namespace InvariantsUniversality.Internal884.Pieces
open ZF Column Walsh
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section
variable {n m i j k A B C D L W S T U V X Y P N a b c d e f g h x y z r s J u v w t p o R E F G Z H I q l K O : M}

theorem compact_cover (h : Schedule k f) (c : Costs f r) (b : Sub B ωₘ) (t : FiniteM B)
    (p : ∀ x, Tape x → Cyl B D x → ∃ i, i ∈ₘ ωₘ ∧ edge r i x) :
    ∃ n, n ∈ₘ ωₘ ∧ ∀ x, Tape x → Cyl B D x → ∃ i, i ∈ₘ n ∧ edge r i x := by
  let L := fun n x => Cyl B D x ∧ ¬∃ i, i ∈ₘ n ∧ edge r i x
  obtain ⟨R,w⟩ := separation (prod ωₘ (power ωₘ))
    (fun z => ∃ n x, IsOP n x z ∧ L n x) (by iu884_formula)
  have v (n x : M) (hn : n ∈ₘ ωₘ) (hx : Tape x) : edge R n x ↔ L n x := by
    rw [edge_iff,w,and_iff_right (op_mem.mpr ⟨hn,power_spec.mpr hx⟩)]
    refine ⟨?_,fun l => ⟨_,_,op_spec.mpr rfl,l⟩⟩
    rintro ⟨_,_,q,l⟩
    obtain ⟨rfl,rfl⟩ := op_inj (op_spec.mp q)
    exact l
  have d : Decreases R := by
    intro i j x hi hj u e
    have hx := power_spec.mp (op_mem.mp ((w _).mp (edge_iff.mp e)).1).2
    obtain ⟨a,z⟩ := (v j x hj hx).mp e
    refine (v _ _ hi hx).mpr ⟨a,?_⟩
    rintro ⟨_,q,l⟩
    exact z ⟨_,u _ q,l⟩
  have cl (n : M) (hn : n ∈ₘ ωₘ) : PrefixClosed (edge R n) := by
    intro x hx miss
    by_cases z : Cyl B D x
    · obtain ⟨V,q,u⟩ := finite_cost h c hn
      have m : x ∈ₘ V := (u _).mpr (Classical.byContradiction fun l => miss ((v _ _ hn hx).mpr ⟨z,l⟩))
      obtain ⟨_,i,y⟩ := ((budget_iff _ _).mp q).1.prefix m
      exact ⟨_,i,fun _ t a e => ((v _ _ hn t).mp e).2 ((u _).mp (y _ t a))⟩
    obtain ⟨_,i,y⟩ := cylinder_closed b t x hx z
    exact ⟨_,i,fun _ t a e => y _ t a ((v _ _ hn t).mp e).1⟩
  by_contra bad
  have ne (n : M) (hn : n ∈ₘ ωₘ) : ∃ x, Tape x ∧ edge R n x := by
    by_contra e
    exact bad ⟨n,hn,fun x hx q => Classical.byContradiction fun y =>
      e ⟨_,hx,(v _ _ hn hx).mpr ⟨q,y⟩⟩⟩
  obtain ⟨x,hx,a⟩ := nested_intersection R d ne cl
  obtain ⟨i,hi,q⟩ := p x hx ((v _ _ zero_nat hx).mp (a _ zero_nat)).1
  exact ((v _ _ (next_nat hi) hx).mp (a _ (next_nat hi))).2 ⟨_,successor_mem _,q⟩

theorem countable_cost (h : Schedule k f) (c : Costs f r) :
    ∃ U, InvariantsUniversality.Internal884.Budget U k ∧
      ∀ x, x ∈ₘ U ↔ ∃ i, i ∈ₘ ωₘ ∧ edge r i x := by
  obtain ⟨U,l⟩ := separation (power ωₘ) (fun x => ∃ i, i ∈ₘ ωₘ ∧ edge r i x) (by iu884_formula)
  have w (x : M) : x ∈ₘ U ↔ ∃ i, i ∈ₘ ωₘ ∧ edge r i x := by
    rw [l]
    refine and_iff_right_of_imp ?_
    rintro ⟨_,hi,p⟩
    obtain ⟨_,_,_,b,t⟩ := c _ hi
    exact ((budget_iff _ _).mp b).1.1 _ ((t _).mpr p)
  refine ⟨U,(budget_iff _ _).mpr ⟨prefix_open_iff.mpr ⟨fun _ e => ((l _).mp e).1,?_⟩,?_⟩,w⟩
  · intro x hx
    obtain ⟨i,hi,e⟩ := (w _).mp hx
    obtain ⟨_,_,_,b,t⟩ := c _ hi
    obtain ⟨_,u,p⟩ := ((budget_iff _ _).mp b).1.prefix ((t _).mpr e)
    exact ⟨_,u,fun _ y z => (w _).mpr ⟨_,hi,(t _).mp (p _ y z)⟩⟩
  · intro B D b t s v
    obtain ⟨_,hn,u⟩ := compact_cover (D:=D) h c b t (fun _ e a => (w _).mp (v _ e a))
    obtain ⟨_,q,g⟩ := finite_cost h c hn
    exact ((budget_iff _ _).mp q).2 _ _ b t s (fun _ e a => (g _).mpr (u _ e a))

theorem remove_open (_a : Sub U (power ωₘ)) (v : OpenBits ωₘ V) (k : M)
    (l : OpenBound ωₘ V (num 1) k) (s : ∀ x, Tape x → ¬x ∈ₘ U → x ∈ₘ V) :
    ∃ K, Sub K U ∧ PrefixClosed (fun x => x ∈ₘ K) ∧
      OuterAbove ωₘ (fun x => ¬x ∈ₘ K) (num 1) k ∧ ∀ x, x ∈ₘ K → ¬x ∈ₘ V := by
  obtain ⟨K,e⟩ := separation U (fun x => ¬x ∈ₘ V) (by iu884_formula)
  have q (x : M) (t : Tape x) (b : ¬ x ∈ₘ K) : x ∈ₘ V :=
    Classical.byContradiction fun r => b ((e _).mpr
      ⟨Classical.byContradiction fun u => r (s _ t u),r⟩)
  refine ⟨_,fun _ u => ((e _).mp u).1,?_,⟨_,v,q,l⟩,fun _ u => ((e _).mp u).2⟩
  intro x hx b
  obtain ⟨_,i,w⟩ := v.prefix (q _ hx b)
  exact ⟨_,i,fun _ t d p => ((e _).mp p).2 (w _ t d)⟩
end
end InvariantsUniversality.Internal884.Pieces

/-! ## Rule -/

namespace InvariantsUniversality.Internal884.Pieces
open ZF Column Walsh
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section
variable {n m i j k A B C D L W S T U V X Y P N a b c d e f g h x y z r s J u v w t p o R E F G Z H I q l K O : M}

def NumberAt (G i a j : M) := ∃ p, IsOP i a p ∧ edge G p j
def Allowance (G f i a d : M) := ∃ j v, NumberAt G i a j ∧ IsSucc j v ∧ edge f v d
def Grid (G : M) := Injection G (prod ωₘ ωₘ) ωₘ

theorem number_iff : NumberAt G i a j ↔ edge G (op i a) j := by
  refine ⟨?_,fun p => ⟨_,op_spec.mpr rfl,p⟩⟩
  rintro ⟨_,e,p⟩
  rwa [op_spec.mp e] at p

theorem allowance (h : Grid G) (s : Schedule k f) (hi : i ∈ₘ ωₘ) (ha : a ∈ₘ ωₘ) :
    ∃ d, d ∈ₘ ωₘ ∧ Allowance G f i a d := by
  obtain ⟨j,p⟩ := h.1.2.1 _ (op_mem.mpr ⟨hi,ha⟩)
  obtain ⟨v,q⟩ := s.1.2.1 _ (next_nat (h.1.val p).2)
  exact ⟨_,(s.1.val q).2,_,_,number_iff.mpr p,mem_succ _,q⟩

theorem allowance_read (h : Grid G) (s : Schedule k f) (v : NumberAt G i a j)
    (t : edge f (succ j) d) (w : Allowance G f i a b) : b = d := by
  obtain ⟨_,_,p,q,e⟩ := w
  obtain rfl := h.1.2.2 _ _ _ (number_iff.mp p) (number_iff.mp v)
  rw [succ_eq q] at e
  exact s.1.2.2 _ _ _ e t

theorem allowance_unique (h : Grid G) (s : Schedule k f)
    (t : Allowance G f i a d) (w : Allowance G f i a b) : b = d := by
  obtain ⟨_,_,p,q,e⟩ := t
  rw [succ_eq q] at e
  exact allowance_read h s p e w

def Label (L a n r : M) := ∃ p, IsOP n r p ∧ edge L a p
def Decision (g a U n : M) := ∃ p, IsOP U n p ∧ edge g a p
def Predict (g a z : M) := ∃ U n, Decision g a U n ∧ ¬Forced n z U
def Reject (R L g a z : M) :=
  (∃ n r, Label L a n r ∧ ¬Restricts z n r) ∨ ∃ b, edge R b a ∧ Predict g b z
def LocalOpen (R L g a U : M) := ∀ z, z ∈ₘ U ↔ Tape z ∧ Reject R L g a z
def Rule (R L G f i g a p : M) := ∃ U n d, IsOP U n p ∧
  Allowance G f i a d ∧ LocalOpen R L g a U ∧ LeastCut U d n
def Partial (D R L G f i g : M) := ∀ a p, edge g a p → a ∈ₘ D ∧
  Rule R L G f i g a p ∧ ∀ b, edge R b a → ∃ y, edge g b y

theorem label_iff : Label L a n r ↔ edge L a (op n r) := by
    refine ⟨?_,fun p => ⟨_,op_spec.mpr rfl,p⟩⟩
    rintro ⟨_,e,p⟩
    rwa [op_spec.mp e] at p

theorem label_info (l : NodeCode c D R L t) (e : edge L a p) :
    ∃ n r, n ∈ₘ ωₘ ∧ p = op n r ∧ ∀ b, ¬edge R b a := by
  obtain ⟨_,_,_,_,u,_,o,h⟩ := l.2.2.2.2 _ (edge_iff.mp e)
  obtain ⟨rfl,rfl⟩ := op_inj o
  exact ⟨_,_,u,rfl,h⟩

theorem reject_ext (e : ∀ b, edge R b a → ∀ p, edge g b p ↔ edge h b p) :
    Reject R L g a z ↔ Reject R L h a z := by
  have k (g h : M) (w : ∀ b, edge R b a → ∀ p, edge g b p → edge h b p)
      (q : Reject R L g a z) : Reject R L h a z := by
    rcases q with l|⟨b,t,_,_,⟨_,u,v⟩,n⟩
    · exact .inl l
    · exact .inr ⟨_,t,_,_,⟨_,u,w _ t _ v⟩,n⟩
  exact ⟨k g h (fun _ t _ => (e _ t _).mp),k h g (fun _ t _ => (e _ t _).mpr)⟩

theorem partial_unique (w : Tree D R) (h : Grid G) (s : Schedule k f)
    (u : Partial D R L G f i g) (v : Partial D R L G f i H)
    (l : edge g a x) (r : edge H a y) : x = y := by
  obtain ⟨S,e⟩ := separation D (fun a => ∃ x y, edge g a x ∧ edge H a y ∧ x ≠ y)
    (by iu884_formula)
  by_contra d
  have ne : S ≠ ∅ₘ := fun z => zero _ (z ▸ ((e _).mpr ⟨(u _ _ l).1,_,_,l,r,d⟩))
  obtain ⟨b,q,o⟩ := w.2.2 _ (fun _ t => ((e _).mp t).1) ne
  obtain ⟨_,_,_,p,p',z⟩ := (e _).mp q
  obtain ⟨_,⟨U,n,d,t,k,j,m⟩,c⟩ := u _ _ p
  obtain ⟨_,⟨V,l',d',t',k',j',m'⟩,c'⟩ := v _ _ p'
  have eq (a : M) (y : edge R a b) (i : M) : edge g a i ↔ edge H a i := by
    constructor
    · intro l
      obtain ⟨x,r⟩ := c' _ y
      have a' : i = x := Classical.byContradiction fun d =>
        o _ ((e _).mpr ⟨(u _ _ l).1,_,_,l,r,d⟩) y
      rwa [a']
    · intro r
      obtain ⟨x,l⟩ := c _ y
      have a' : x = i := Classical.byContradiction fun d =>
        o _ ((e _).mpr ⟨(u _ _ l).1,_,_,l,r,d⟩) y
      rwa [← a']
  obtain rfl := allowance_unique h s k k'
  have a' : U = V := ZF.ext fun z => (j z).trans
    ((and_congr_right fun _ => reject_ext eq).trans (j' z).symm)
  subst V
  obtain rfl := cut_unique m m'
  exact z ((op_spec.mp t).trans (op_spec.mp t').symm)
end
end InvariantsUniversality.Internal884.Pieces

/-! ## Recursion -/

namespace InvariantsUniversality.Internal884.Pieces
open ZF Column Walsh
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section
variable {n m i j k A B C D L W S T U V X Y P N a b c d e f g h x y z r s J u v w t p o R E F G Z H I q l K O : M}

theorem rule_ext (e : ∀ b, edge R b a → ∀ p, edge g b p ↔ edge h b p)
    (q : Rule R L G f i g a p) : Rule R L G f i h a p := by
  obtain ⟨_,_,_,u,v,t,l⟩ := q
  exact ⟨_,_,_,u,v,fun _ => (t _).trans (and_congr_right fun _ => reject_ext e),l⟩

theorem child_in (t : Tree D R) (e : edge R b a) : b ∈ₘ D :=
  (op_mem.mp (t.2.1 _ (edge_iff.mp e))).1

theorem rule_open (l : NodeCode c D R L t) (u : Partial D R L G f i g)
    (w : LocalOpen R L g a U) : OpenBits ωₘ U := by
  apply prefix_open_iff.mpr
  refine ⟨fun _ e => power_spec.mpr ((w _).mp e).1,?_⟩
  intro x hx
  rcases ((w _).mp hx).2 with ⟨n,r,e,v⟩|⟨b,z,V,n,⟨_,q,k⟩,j⟩
  · obtain ⟨_,_,hn,s,_⟩ := label_info l (label_iff.mp e)
    obtain ⟨rfl,rfl⟩ := op_inj s
    refine ⟨_,hn,?_⟩
    intro y hy d
    refine (w _).mpr ⟨hy,.inl ⟨_,_,e,fun h => v ?_⟩⟩
    exact fun i => (h _).trans (and_congr_left fun hi => (d _ hi).symm)
  · obtain ⟨_,⟨_,_,_,p,_,_,s⟩,_⟩ := u _ _ k
    obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp p).symm.trans (op_spec.mp q))
    refine ⟨_,s.1,fun _ hy d => (w _).mpr ⟨hy,.inr ⟨_,z,_,_,⟨_,q,k⟩,?_⟩⟩⟩
    exact fun a => j fun _ h e => a _ h (d.symm.trans e)

def Available (D R L G f i a p : M) := ∃ g, Partial D R L G f i g ∧ edge g a p
def Complete (D R L G f i g : M) :=
  Partial D R L G f i g ∧ ∀ a, a ∈ₘ D → ∃ p, edge g a p

theorem all_partial (l : NodeCode c D R L t) (h : Grid G) (s : Schedule k f) (i : M) :
    ∃ g, Partial D R L G f i g ∧ ∀ a p, edge g a p ↔ Available D R L G f i a p := by
  let W := prod D (prod (power (power ωₘ)) ωₘ)
  obtain ⟨g,w⟩ := separation W (fun z => ∃ a p, IsOP a p z ∧ Available D R L G f i a p)
    (by iu884_formula)
  have a (x y : M) : edge g x y ↔ Available D R L G f i x y := by
    rw [edge_iff,w]
    constructor
    · rintro ⟨_,_,_,z,m⟩
      obtain ⟨rfl,rfl⟩ := op_inj (op_spec.mp z)
      exact m
    · intro e
      obtain ⟨_,u,b⟩ := e
      obtain ⟨i',⟨_,_,_,o,_,d,q⟩,_⟩ := u _ _ b
      refine ⟨op_mem.mpr ⟨i',?_⟩,_,_,op_spec.mpr rfl,_,u,b⟩
      rw [op_spec.mp o]
      exact op_mem.mpr ⟨power_spec.mpr (fun x hx => power_spec.mpr ((d x).mp hx).1),q.1⟩
  refine ⟨g,?_,a⟩
  intro x p e
  obtain ⟨r,u,b⟩ := (a _ _).mp e
  obtain ⟨m,v,o⟩ := u _ _ b
  refine ⟨m,rule_ext ?_ v,?_⟩
  · intro y hy p
    rw [a]
    refine ⟨fun j => ⟨_,u,j⟩,?_⟩
    rintro ⟨_,q,d⟩
    obtain ⟨_,t⟩ := o _ hy
    rwa [← partial_unique l.2.1 h s u q t d]
  · intro y hy
    obtain ⟨_,d⟩ := o _ hy
    exact ⟨_,(a _ _).mpr ⟨_,u,d⟩⟩

theorem complete_codes (l : NodeCode c D R L t) (h : Grid G) (s : Schedule k f)
    (hi : i ∈ₘ ωₘ) : ∃ g, Complete D R L G f i g := by
  obtain ⟨g,u,v⟩ := all_partial l h s i
  refine ⟨g,u,?_⟩
  intro x hx
  by_contra d
  obtain ⟨S,m⟩ := separation D (fun a => ¬∃ p, edge g a p) (by iu884_formula)
  have ne : S ≠ ∅ₘ := fun z => zero _ (z ▸ ((m _).mpr ⟨hx,d⟩))
  obtain ⟨a,w,b⟩ := l.2.1.2.2 S (fun _ p => ((m _).mp p).1) ne
  obtain ⟨ha,y⟩ := (m _).mp w
  have sub (z : M) (r : edge R z a) : ∃ p, edge g z p :=
    Classical.byContradiction fun j => b _ ((m _).mpr ⟨child_in l.2.1 r,j⟩) r
  obtain ⟨U,u'⟩ := separation (power ωₘ) (Reject R L g a) (by iu884_formula)
  have e : LocalOpen R L g a U := fun z => (u' z).trans (and_congr_left fun _ => power_spec)
  obtain ⟨_,hd,p⟩ := allowance h s hi (l.2.1.1 _ ha)
  obtain ⟨n,o⟩ := cut_exists (rule_open l u e) hd
  let g' := insertM (op a (op U n)) g
  have z (x t : M) : edge g' x t ↔ edge g x t ∨ x = a ∧ t = op U n := by
    rw [edge_iff,add_spec,edge_iff,op_eq]
  have grow (x : M) (q : ∃ t, edge g x t) : ∃ t, edge g' x t := by
    obtain ⟨_,r⟩ := q
    exact ⟨_,(z _ _).mpr (.inl r)⟩
  have same (x : M) (q : ∃ t, edge g x t) (t : M) : edge g x t ↔ edge g' x t := by
    rw [z,or_iff_left]
    exact fun l => y (l.1 ▸ q)
  have partial' : Partial D R L G f i g' := by
    intro x t k
    rcases (z _ _).mp k with r|⟨rfl,rfl⟩
    · obtain ⟨l',t',b'⟩ := u _ _ r
      exact ⟨l',rule_ext (fun _ j => same _ (b' _ j)) t',fun _ j => grow _ (b' _ j)⟩
    · exact ⟨ha,rule_ext (fun _ j => same _ (sub _ j)) ⟨_,_,_,op_spec.mpr rfl,p,e,o⟩,
        fun _ j => grow _ (sub _ j)⟩
  exact y ⟨_,(v _ _).mpr ⟨_,partial',(z _ _).mpr (.inr ⟨rfl,rfl⟩)⟩⟩
end
end InvariantsUniversality.Internal884.Pieces

/-! ## Discard -/

namespace InvariantsUniversality.Internal884.Pieces
open ZF Column Walsh
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section
variable {n m i j k A B C D L W S T U V X Y P N a b c d e f g h x y z r s J u v w t p o R E F G Z H I q l K O : M}

def Loss (P : M → M → M → Prop) (i x : M) :=
  ∃ U n, P i U n ∧ x ∈ₘ U ∧ ¬Forced n x U

theorem loss_cover (s : Schedule k f) (P : M → M → M → Prop)
    (fo : FO (fun e : Unit → M => ∃ i x, IsOP i x (e ()) ∧ Loss P i x))
    (uniq : ∀ i U n V m, P i U n → P i V m → U = V ∧ n = m)
    (cost : ∀ i U n, P i U n → ∃ d, edge f (succ i) d ∧ Cut U d n) :
    ∃ W, InvariantsUniversality.Internal884.Budget W k ∧
      ∀ i U n x, i ∈ₘ ωₘ → P i U n → x ∈ₘ U → ¬ x ∈ₘ W → Forced n x U := by
  obtain ⟨r,e⟩ := separation (prod ωₘ (power ωₘ)) (fun z => ∃ i x, IsOP i x z ∧ Loss P i x) fo
  have l (i x : M) (hi : i ∈ₘ ωₘ) : edge r i x ↔ Loss P i x := by
    rw [edge_iff,e]
    constructor
    · rintro ⟨_,_,_,t,v⟩
      obtain ⟨rfl,rfl⟩ := op_inj (op_spec.mp t)
      exact v
    · rintro ⟨U,n,a,p,q⟩
      obtain ⟨_,_,_,u,b⟩ := cost _ _ _ a
      exact ⟨op_mem.mpr ⟨hi,((budget_iff _ _).mp b).1.1 _ ((u _).mpr ⟨p,q⟩)⟩,
        _,_,op_spec.mpr rfl,U,n,a,p,q⟩
  have c : Costs f r := by
    intro i hi
    by_cases h : ∃ U n, P i U n
    · obtain ⟨U,n,p⟩ := h
      obtain ⟨_,q,V,v,b⟩ := cost _ _ _ p
      refine ⟨_,_,q,b,?_⟩
      intro x
      rw [l _ _ hi,v]
      refine ⟨fun h => ⟨_,_,p,h⟩,?_⟩
      rintro ⟨_,_,p',t⟩
      obtain ⟨rfl,rfl⟩ := uniq _ _ _ _ _ p p'
      exact t
    · obtain ⟨_,w⟩ := s.1.2.1 _ (next_nat hi)
      refine ⟨_,_,w,empty_cost _,?_⟩
      intro x
      rw [l _ _ hi]
      exact iff_of_false (zero _) (by rintro ⟨_,_,a,_⟩;exact h ⟨_,_,a⟩)
  obtain ⟨W,b,w⟩ := countable_cost s c
  exact ⟨W,b,fun _ _ _ _ hi p a z => Classical.byContradiction fun t =>
    z ((w _).mpr ⟨_,hi,(l _ _ hi).mpr ⟨_,_,p,a,t⟩⟩)⟩

def Shape (c D R L t : M) := ∃ b q, IsOP L t b ∧ IsOP R b q ∧ IsOP D q c
def NodeAt (codes G f j U n : M) := ∃ i a c D R L t p, NumberAt G i a j ∧
  edge codes i c ∧ Shape c D R L t ∧ IsOP U n p ∧ Available D R L G f i a p

theorem shape_iff : Shape c D R L t ↔ c = op D (op R (op L t)) := by
  constructor
  · rintro ⟨_,_,p,q,u⟩
    rw [op_spec.mp u,op_spec.mp q,op_spec.mp p]
  · rintro rfl
    exact ⟨_,_,op_spec.mpr rfl,op_spec.mpr rfl,op_spec.mpr rfl⟩

variable {codes : M}
theorem real_node (a : Readout h codes) (e : edge codes i c) (b : Shape c D R L t) :
    NodeCode c D R L t := by
  obtain ⟨_,_,_,_,_,w⟩ := Graph.typed (B:=fun c => ∃ D R L t, NodeCode c D R L t) a.2.1 e
  obtain ⟨rfl,q⟩ := op_inj (w.1.symm.trans (shape_iff.mp b))
  obtain ⟨rfl,z⟩ := op_inj q
  obtain ⟨rfl,rfl⟩ := op_inj z
  exact w

theorem code_loss (a : Readout h codes) (g : Grid G) (s : Schedule k f) :
    ∃ W, InvariantsUniversality.Internal884.Budget W k ∧
      ∀ j U n x, j ∈ₘ ωₘ → NodeAt codes G f j U n → x ∈ₘ U → ¬ x ∈ₘ W → Forced n x U := by
  refine loss_cover s (NodeAt codes G f) (by iu884_formula) ?_ ?_
  · rintro j U n V m ⟨_,_,_,_,_,_,_,_,i,e,b,l,u,p,q⟩ ⟨_,_,_,_,_,_,_,_,i',e',b',l',u',p',q'⟩
    obtain ⟨rfl,rfl⟩ := op_inj (g.2 _ _ _ (number_iff.mp i) (number_iff.mp i'))
    obtain rfl := a.2.1.2.2 _ _ _ e e'
    obtain ⟨rfl,t⟩ := op_inj ((shape_iff.mp b).symm.trans (shape_iff.mp b'))
    obtain ⟨rfl,v⟩ := op_inj t
    obtain ⟨rfl,rfl⟩ := op_inj v
    obtain rfl := partial_unique (real_node a e b).2.1 g s p p' q q'
    exact op_inj ((op_spec.mp l).symm.trans (op_spec.mp l'))
  · rintro j U n ⟨_,_,_,_,_,_,_,_,v,_,_,l,_,p,q⟩
    obtain ⟨_,⟨_,_,_,o,⟨_,_,i,t,e⟩,_,m⟩,_⟩ := p _ _ q
    obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp o).symm.trans (op_spec.mp l))
    obtain rfl := g.1.2.2 _ _ _ (number_iff.mp v) (number_iff.mp i)
    rw [succ_eq t] at e
    exact ⟨_,e,m.2.1⟩
end
end InvariantsUniversality.Internal884.Pieces

/-! ## Truth -/

namespace InvariantsUniversality.Internal884.Pieces
open ZF Column Walsh
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section
variable {n m i j k A B C D L W S T U V X Y P N a b c d e f g h x y z r s J u v w t p o R E F G Z H I q l K O : M}

variable {codes : M}
def Accurate (codes G f W : M) :=
  ∀ j U n x, j ∈ₘ ωₘ → NodeAt codes G f j U n → x ∈ₘ U → ¬ x ∈ₘ W → Forced n x U

theorem prediction (w : Tree D R) (h : Grid G) (s : Schedule k f)
    (u : Partial D R L G f i g) (e : edge g a p) (l : IsOP U n p) :
    Predict g a x ↔ ¬ Forced n x U := by
  refine ⟨?_,fun b => ⟨_,_,⟨_,l,e⟩,b⟩⟩
  rintro ⟨_,_,⟨_,m,r⟩,b⟩
  obtain rfl := partial_unique w h s u u e r
  obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp l).symm.trans (op_spec.mp m))
  exact b

theorem truth_step (l : NodeCode c D R L t)
    (v : Valuation D R L z V) (ha : a ∈ₘ D)
    (q : ∀ b, edge R b a → (Predict g b z ↔ b ∈ₘ V)) :
    ¬Reject R L g a z ↔ a ∈ₘ V := by
  rw [v.2 _ ha]
  constructor
  · intro e
    by_cases h : ∃ p, edge L a p
    · obtain ⟨_,o⟩ := h
      obtain ⟨n,r,_,rfl,_⟩ := label_info l o
      exact .inl ⟨_,_,o,Classical.byContradiction fun k =>
        e (.inl ⟨_,_,label_iff.mpr o,k⟩)⟩
    · exact .inr ⟨h,fun b h v => e (.inr ⟨_,h,(q _ h).mpr v⟩)⟩
  · rintro (⟨_,_,p,k⟩|⟨h,w⟩) (⟨_,_,o,b⟩|⟨_,e,y⟩)
    · obtain ⟨rfl,rfl⟩ := op_inj (l.2.2.2.1 _ _ _ p (label_iff.mp o))
      exact b k
    · obtain ⟨_,_,_,_,r⟩ := label_info l p
      exact r _ e
    · exact h ⟨_,label_iff.mp o⟩
    · exact w _ e ((q _ e).mp y)

theorem truthful (l : NodeCode c D R L t) (h : Grid G) (s : Schedule k f)
    (e : edge codes i c) (hi : i ∈ₘ ωₘ) (p : Complete D R L G f i g)
    (w : Accurate codes G f W) (z' : Tape z) (o : ¬z ∈ₘ W)
    (v : Valuation D R L z V) (a : M) (ha : a ∈ₘ D) :
    Predict g a z ↔ a ∈ₘ V := by
  obtain ⟨S,u⟩ := separation D (fun b => ¬(Predict g b z ↔ b ∈ₘ V)) (by iu884_formula)
  by_contra bad
  have ne : S ≠ ∅ₘ := fun y => zero _ (y ▸ ((u _).mpr ⟨ha,bad⟩))
  obtain ⟨x,q,b⟩ := l.2.1.2.2 _ (fun _ v => ((u _).mp v).1) ne
  obtain ⟨dx,y⟩ := (u _).mp q
  obtain ⟨_,k⟩ := p.2 _ dx
  obtain ⟨_,⟨U,n,_,r,_,t',_⟩,_⟩ := p.1 _ _ k
  obtain ⟨j,d⟩ := h.1.2.1 _ (op_mem.mpr ⟨hi,l.2.1.1 _ dx⟩)
  have t : NodeAt codes G f j U n :=
    ⟨_,_,_,_,_,_,_,_,number_iff.mpr d,e,shape_iff.mpr l.1,r,_,p.1,k⟩
  have corr : Forced n z U ↔ Reject R L g x z := by
    refine ⟨fun f => ((t' _).mp (f _ z' (fun _ _ => Iff.rfl))).2,?_⟩
    exact fun u => w _ _ _ _ (h.1.val d).2 t ((t' _).mpr ⟨z',u⟩) o
  exact y ((prediction l.2.1 h s p.1 k r).trans ((not_congr corr).trans
    (truth_step l v dx (fun _ j => Classical.byContradiction
      fun m => b _ ((u _).mpr ⟨child_in l.2.1 j,m⟩) j))))

theorem correct_bit (read : Readout H codes) (l : NodeCode c D R L t)
    (h : Grid G) (s : Schedule k f) (e : edge codes i c)
    (p : Complete D R L G f i g) (w : Accurate codes G f W)
    (z' : Tape z) (o : ¬z ∈ₘ W) : Predict g t z ↔ Evaluates c z True := by
  obtain ⟨y,u⟩ := read.1.2.1 _ (power_spec.mpr z')
  have b := read.2.2 _ _ _ _ u e
  have readbit : (i ∈ₘ y) ↔ Evaluates c z True := by
    refine ⟨fun a => ?_,fun a => (evaluates_unique b a).mpr trivial⟩
    rwa [← iff_true_intro a]
  obtain ⟨_,_,_,_,_,q,a,d,m⟩ := b
  obtain ⟨rfl,j⟩ := op_inj (l.1.symm.trans q.1)
  obtain ⟨rfl,j'⟩ := op_inj j
  obtain ⟨rfl,rfl⟩ := op_inj j'
  have hi := (Graph.typed (B:=fun c => ∃ D R L t, NodeCode c D R L t) read.2.1 e).1
  exact (truthful l h s e hi p w z' o ⟨a,m⟩ _ l.2.2.1).trans (d.trans readbit)

theorem continuous_codes (read : Readout H codes) (h : Grid G) (s : Schedule k f)
    (w : Accurate codes G f W) (b : Sub K (power ωₘ)) (q : ∀ z, z ∈ₘ K → ¬ z ∈ₘ W) :
    CodesContinuous codes K := by
  intro x hx i c e
  obtain ⟨hi,_,_,_,_,l⟩ := Graph.typed (B:=fun c => ∃ D R L t, NodeCode c D R L t) read.2.1 e
  obtain ⟨g,p⟩ := complete_codes l h s hi
  obtain ⟨_,t⟩ := p.2 _ l.2.2.1
  obtain ⟨_,⟨_,_,_,r,_,_,a⟩,_⟩ := p.1 _ _ t
  refine ⟨_,a.1,?_⟩
  intro y hy d
  rw [← correct_bit read l h s e p w (power_spec.mp (b _ hx)) (q _ hx),
    ← correct_bit read l h s e p w (power_spec.mp (b _ hy)) (q _ hy),
    prediction l.2.1 h s p.1 t r,prediction l.2.1 h s p.1 t r]
  exact not_congr ⟨fun k z hz v => k z hz (d.trans v),fun k z hz v => k z hz (d.symm.trans v)⟩
end
end InvariantsUniversality.Internal884.Pieces

/-! ## Sheets -/

namespace InvariantsUniversality.Internal884.Pieces
open ZF Column Walsh
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section
variable {n m i j k A B C D L W S T U V X Y P N a b c d e f g h x y z r s J u v w t p o R E F G Z H I q l K O : M}

variable {codes : M}

theorem prune (b : Sub E (power ωₘ))
    (d : OuterAbove ωₘ (fun x => ¬x ∈ₘ E) (num 1) q)
    (v : InvariantsUniversality.Internal884.Budget W q)
    (hk : k ∈ₘ ωₘ) (hq : q ∈ₘ ωₘ) (o : Embeds (prod k (num 2)) q) :
    ∃ K, Sub K E ∧ PrefixClosed (fun x => x ∈ₘ K) ∧
      OuterAbove ωₘ (fun x => ¬x ∈ₘ K) (num 1) k ∧ ∀ x, x ∈ₘ K → ¬x ∈ₘ W := by
  obtain ⟨U,l,z,m⟩ := d
  obtain ⟨r,s⟩ := (budget_iff _ _).mp v
  obtain ⟨Y,e,t⟩ := cheaper l m r s hk hq o
  obtain ⟨t',w⟩ := (budget_iff _ _).mp t
  obtain ⟨K,i,c,h,j⟩ := remove_open b t' k w (fun _ hx p => (e _).mpr (.inl (z _ hx p)))
  exact ⟨K,i,c,h,fun _ hx p => j _ hx ((e _).mpr (.inr p))⟩

theorem large_readout (read : Readout h codes) (b : Sub E (power ωₘ))
    (v : FairAE ωₘ (fun z => z ∈ₘ E)) (hk : k ∈ₘ ωₘ) :
    ∃ K, Sub K E ∧ PrefixClosed (fun x => x ∈ₘ K) ∧ CodesContinuous codes K ∧
      OuterAbove ωₘ (fun x => ¬x ∈ₘ K) (num 1) k := by
  obtain ⟨q,hq,_,o⟩ := twice_cost hk
  obtain ⟨f,s⟩ := schedule_exists hq
  obtain ⟨G,g⟩ := grid_embedding (M:=M) (sub_self ωₘ)
  have grid : Grid G := g
  obtain ⟨W,l,w⟩ := code_loss read grid s
  obtain ⟨K,y,c,u,z⟩ := prune b (v _ hq) l hk hq o
  exact ⟨K,y,c,continuous_codes read grid s w (sub_trans y b) z,u⟩

def Below (K L i x : M) := x ∈ₘ K ∧ ∃ j, j ∈ₘ i ∧ edge L x j
def OutsidePiece (K L i U : M) := ∀ x, x ∈ₘ U ↔ Tape x ∧ ¬Below K L i x
def PieceCut (K L f i U n : M) := OutsidePiece K L i U ∧
  ∃ j d, IsSucc i j ∧ edge f j d ∧ LeastCut U d n

theorem cutoff_cover (s : Schedule k f) (K L : M) :
    ∃ W, InvariantsUniversality.Internal884.Budget W k ∧
      ∀ i U n x, i ∈ₘ ωₘ → PieceCut K L f i U n → x ∈ₘ U → ¬ x ∈ₘ W → Forced n x U := by
  refine loss_cover s (PieceCut K L f) (by iu884_formula) ?_ ?_
  · rintro i U n V m ⟨v,_,_,a,b,c⟩ ⟨w,_,_,p,q,r⟩
    have e : U = V := ZF.ext fun _ => (v _).trans (w _).symm
    subst V
    rw [succ_eq a] at b
    rw [succ_eq p] at q
    obtain rfl := s.1.2.2 _ _ _ b q
    exact ⟨rfl,cut_unique c r⟩
  · rintro i U n ⟨_,_,_,a,b,c⟩
    rw [succ_eq a] at b
    exact ⟨_,b,c.2.1⟩

theorem piece_cut_exists (r : Moves p R) (g : Good h E R G K)
    (l : MapOn L E ωₘ) (w : ∀ z n, edge L z n ↔ z ∈ₘ E ∧ FirstThreshold h E R z n)
    (s : Schedule k f) (hi : i ∈ₘ ωₘ) : ∃ U n, PieceCut K L f i U n := by
  obtain ⟨V,v,_,cl,_⟩ := closed_pieces r g l w hi
  obtain ⟨U,u,j⟩ := prefix_open (fun x => x ∈ₘ V) (by iu884_formula) cl
  obtain ⟨_,e⟩ := s.1.2.1 _ (next_nat hi)
  obtain ⟨_,t⟩ := cut_exists u (s.1.val e).2
  refine ⟨U,_,?_,_,_,mem_succ _,e,t⟩
  intro x
  have b : x ∈ₘ V ↔ Below K L i x := v _
  exact ⟨fun h => ⟨power_spec.mp (u.1 _ h),fun a =>
    (j x (power_spec.mp (u.1 _ h))).mp h (b.mpr a)⟩,
    fun a => (j x a.1).mpr (fun h => a.2 (b.mp h))⟩
end
end InvariantsUniversality.Internal884.Pieces

/-! ## Threshold -/

namespace InvariantsUniversality.Internal884.Pieces
open ZF Column Walsh
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section
variable {n m i j k A B C D L W S T U V X Y P N a b c d e f g h x y z r s J u v w t p o R E F G Z H I q l K O : M}

variable {codes : M}

theorem bounded_piece (g : Good h E R G K) (l : MapOn L E ωₘ)
    (u : Sub Y K) (cl : PrefixClosed (fun x => x ∈ₘ Y))
    (o : ∀ i, i ∈ₘ ωₘ → ∃ U n, OutsidePiece K L i U ∧ n ∈ₘ ωₘ ∧
      ∀ x, x ∈ₘ Y → x ∈ₘ U → Forced n x U) :
    ∃ i, i ∈ₘ ωₘ ∧ ∀ x, x ∈ₘ Y → Below K L i x := by
  obtain ⟨B,b⟩ := separation (prod ωₘ Y) (fun q =>
    ∃ i x, IsOP i x q ∧ ¬Below K L i x) (by iu884_formula)
  have t (i x : M) : edge B i x ↔ i ∈ₘ ωₘ ∧ x ∈ₘ Y ∧ ¬Below K L i x := by
    rw [edge_iff,b,op_mem]
    refine ⟨?_,fun w => ⟨⟨w.1,w.2.1⟩,_,_,op_spec.mpr rfl,w.2.2⟩⟩
    rintro ⟨⟨a,c⟩,_,_,d,r⟩
    obtain ⟨rfl,rfl⟩ := op_inj (op_spec.mp d)
    exact ⟨a,c,r⟩
  have d : Decreases B := by
    intro i j x hi _ s p
    obtain ⟨_,v,q⟩ := (t _ _).mp p
    refine (t _ _).mpr ⟨hi,v,?_⟩
    rintro ⟨y,_,e,r⟩
    exact q ⟨y,_,s _ e,r⟩
  have yt : Sub Y (power ωₘ) := sub_trans (sub_trans u g.2.2.2.2.1) (sub_trans g.2.1 g.1)
  have c (i : M) (hi : i ∈ₘ ωₘ) : PrefixClosed (edge B i) := by
    intro x hx p
    by_cases a : x ∈ₘ Y
    · obtain ⟨U,n,q,hn,v⟩ := o _ hi
      refine ⟨n,hn,?_⟩
      intro y hy z e
      obtain ⟨_,w,s⟩ := (t _ _).mp e
      have f := v y w ((q _).mpr ⟨hy,s⟩)
      exact p ((t _ _).mpr ⟨hi,a,((q _).mp (f _ hx z.symm)).2⟩)
    obtain ⟨n,hn,q⟩ := cl _ hx a
    exact ⟨n,hn,fun _ hy z e => q _ hy z ((t _ _).mp e).2.1⟩
  by_contra bad
  have ne (i : M) (hi : i ∈ₘ ωₘ) : ∃ x, Tape x ∧ edge B i x := by
    by_contra b
    exact bad ⟨i,hi,fun x hx => Classical.byContradiction fun z =>
      b ⟨_,power_spec.mp (yt _ hx),(t _ _).mpr ⟨hi,hx,z⟩⟩⟩
  obtain ⟨x,_,p⟩ := nested_intersection B d ne c
  have k := u _ ((t _ _).mp (p _ zero_nat)).2.1
  obtain ⟨i,hi,q⟩ := piece_cover g l k
  obtain ⟨V,v⟩ := separation K (fun x => ∃ j, j ∈ₘ i ∧ edge L x j) (by iu884_formula)
  exact ((t _ _).mp (p _ hi)).2.2 ((v _).mp (q V v))

theorem regular_moves (r : Moves p R) (a : Readout h codes)
    (b : Sub E (power ωₘ)) (he : FairAE ωₘ (fun z => z ∈ₘ E))
    (l : MapOn L E ωₘ) (w : ∀ z n, edge L z n ↔ z ∈ₘ E ∧ FirstThreshold h E R z n)
    (hd : d ∈ₘ ωₘ) :
    ∃ V i, i ∈ₘ ωₘ ∧ Sub V E ∧ PrefixClosed (fun x => x ∈ₘ V) ∧
      ContinuousBits h V ∧ DiscreteOn V L ∧
      (∀ x, x ∈ₘ V → ∃ j, j ∈ₘ i ∧ edge L x j) ∧
      OuterAbove ωₘ (fun z => ¬z ∈ₘ V) (num 1) d := by
  obtain ⟨q,hq,_,e⟩ := twice_cost hd
  obtain ⟨j,hj,_,o⟩ := simultaneous_cost r a b hq
  obtain ⟨G,m,cl,t,u⟩ := large_readout a b he hj
  obtain ⟨K,g,z⟩ := o G m cl t u
  obtain ⟨f,s⟩ := schedule_exists hq
  obtain ⟨W,y,v⟩ := cutoff_cover s K L
  have kt := sub_trans (sub_trans g.2.2.2.2.1 m) b
  obtain ⟨Y,p,c,⟨O,o',q',d'⟩,h'⟩ := prune kt z y hd hq e
  have sep (i : M) (hi : i ∈ₘ ωₘ) : ∃ U n, OutsidePiece K L i U ∧ n ∈ₘ ωₘ ∧
      ∀ x, x ∈ₘ Y → x ∈ₘ U → Forced n x U := by
    obtain ⟨_,_,r⟩ := piece_cut_exists r g l w s hi
    obtain ⟨_,_,_,_,n⟩ := r.2
    exact ⟨_,_,r.1,n.1,fun _ hx a => v _ _ _ _ hi r a (h' _ hx)⟩
  obtain ⟨i,hi,j⟩ := bounded_piece g l p c sep
  obtain ⟨V,v',ve,vc,vt,vl⟩ := closed_pieces r g l w hi
  exact ⟨V,i,hi,ve,vc,vt,vl,fun _ hx => ((v' _).mp hx).2,
    O,o',fun x hx n => q' _ hx (fun y => n ((v' _).mpr (j _ y))),d'⟩
end
end InvariantsUniversality.Internal884.Pieces

/-! ## Assembly -/

namespace InvariantsUniversality.Internal884.Pieces
open ZF Column Walsh
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
noncomputable section
variable {n m i j k A B C D L W S T U V X Y P N a b c d e f g h x y z r s J u v w t p o R E F G Z H I q l K O : M}

variable {codes : M}

/-- The regularity argument is needed only for the actual internally
finite move graph returned by ColumnComparison. No regularity of an
arbitrary relation and no determinacy premise enter this estimate. -/
theorem approximation (hi : Initial I) (ha : TapeList I a)
    (hF : ArbitraryMap I F) (hf : Bijection f (prod I ωₘ) ωₘ)
    (hc : Readout h codes) (et : Sub E (power ωₘ)) (he : FairAE ωₘ (fun z => z ∈ₘ E))
    (hl : ∀ z y, z ∈ₘ E → edge h z y → SelectRelation I a F f z y) :
    Approximation h E := by
  obtain ⟨p,R,m,s,t⟩ := column_comparison M I a f hi ha hf
  obtain ⟨L,l,w⟩ := threshold_graph m s hF hc et hl
  intro k hk four S bank
  obtain ⟨d,hd,kd,bound⟩ := t k hk four
  obtain ⟨K,_,_,ke,cl,ct,u,_,v⟩ := regular_moves m hc et he l w hd
  have kt := sub_trans ke et
  obtain ⟨T,r⟩ := bank_exists d
  exact ⟨K,R,kt,ke,cl,ct,((thin_iff r _).mpr v).weaken (budget_mono r bank kd),
    cutoff_continuity ke l w u,bound K kt cl v⟩

theorem energy_regularity (M : Type u) [lang.Structure M] [ZF M] : EnergyRegularity M :=
  fun _ _ _ _ _ _ _ _ => approximation

/-- An internal local readout suffices, even without AD. This is not
a construction of the readout for an arbitrary quotient-valued graph. -/
theorem constant_of_lift (hi : Initial I) (ha : TapeList I a)
    (hF : ArbitraryMap I F) (hf : Bijection f (prod I ωₘ) ωₘ)
    (lift : Lift I a F f) : ConstantLaw I a F := by
  obtain ⟨h,codes,E,hc,et,he,hl⟩ := lift
  exact consume_lift hf hc hl (approximation_to_windows (approximation hi ha hF hf hc et he hl))

/-- Explicit conditional boundary. The separate same-model selector
is not supplied by either of the new modules. -/
theorem whole_of_selector (M : Type u) [lang.Structure M] [ZF M]
    (sel : MeasureSelector M) : Whole M :=
  reduction M sel (energy_regularity M)
end
end InvariantsUniversality.Internal884.Pieces
