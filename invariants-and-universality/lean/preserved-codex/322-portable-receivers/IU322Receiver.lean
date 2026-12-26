import IU322Transfer

/-! Arbitrary internal functions and finite supports. -/
open IU823FO IU16410 Set Function
open scoped Classical
noncomputable section
namespace IU322.Internal
universe u
variable (M : Model.{u})

def injection (e A B : M.obj) :=
  On M e A (read M e) ∧ (∀ x, M.mem x A → M.mem (read M e x) B) ∧
    ∀ x y, M.mem x A → M.mem y A → read M e x = read M e y → x = y

theorem mapped {e A B : M.obj} (h : injection M e A B) {p} (k : M.mem p (pairs M A)) :
    M.mem (onPair M e p) (pairs M B) := by
  obtain ⟨a,b,ha,hb,ne,rfl⟩ := (mem_pairs M _ _).mp k
  let x : Vec M := fun i => if i = 0 then a else b
  exact (mem_pairs M _ _).mpr ⟨_,_,h.2.1 a ha,h.2.1 b hb,
    fun eq => ne (h.2.2 _ _ ha hb eq),onPair_eq M e x⟩

/-- The induced pair map, its composition with an arbitrary graph,
and the equality test of the composition are all actual internal sets. -/
theorem graph_composition (e g A B : M.obj) (he : injection M e A B)
    (hg : On M g (pairs M B) (read M g)) :
    (∃ E, On M E (pairs M A) (onPair M e)) ∧
    ∃ G, On M G (pairs M A) (read M g ∘ onPair M e) ∧
      (∀ p, M.mem p (pairs M A) → M.atPair g (onPair M e p) (read M G p)) ∧
      ∃ Q, ∀ p q, M.mem (M.ordered p q) Q ↔ M.mem p (pairs M A) ∧
        M.mem q (pairs M A) ∧ read M g (onPair M e p) = read M g (onPair M e q) := by
  have v := onPairV M e (rootV M)
  obtain ⟨G,h⟩ := graph_exists M (pairs M A) ((V.const g).rd v)
  obtain ⟨Q,q⟩ := equality_graph M (pairs M A) G
  refine ⟨graph_exists M _ v,G,h,fun p hp => ?_,Q,fun p r => (q _ _).trans
    (and_congr_right fun hp => and_congr_right fun hr => by
      rw [graph_read M h hp,graph_read M h hr])⟩
  rw [graph_read M h hp]
  exact (hg _).mpr ⟨_,mapped M he hp,rfl⟩

def ruleCode (r : Rule) := M.ordered (bitSet M (separate r))
    (M.ordered (num M (cIndex r).val) (num M (sIndex r).val))

theorem ruleCode_inj : Injective (ruleCode M) := by
  rintro (⟨i,j⟩|i) (⟨k,l⟩|k) <;>
    simp [ruleCode,ord_iff,(bit_inj M).eq_iff,(num_inj M).eq_iff,separate,
      cIndex,sIndex,Fin.val_inj]
  exact fun e _ => e

/-- A single internal table of the fifteen graph realizations. -/
theorem rule_table (A : M.obj) :
    ∃ T, ∀ z, M.mem z T ↔ ∃ r : Rule, ∃ g,
      z = M.ordered (ruleCode M r) g ∧ On M g (pairs M A) (actual M r) := by
  choose g hg using fun r => graph_exists M (pairs M A) (actualV M r (rootV M))
  obtain ⟨T,hT⟩ := finite_set M _ (finite_range fun r => M.ordered (ruleCode M r) (g r))
  refine ⟨T,fun z => (hT z).trans ⟨?_,?_⟩⟩
  · rintro ⟨r,rfl⟩
    exact ⟨r,_,rfl,hg r⟩
  · rintro ⟨r,v,rfl,h⟩
    exact ⟨r,congrArg (M.ordered _) (M.ext _ _ fun w => (hg r w).trans (h w).symm)⟩

/-- Membership in the intersection of all inputs on which w occurs. -/
def supp (v : M.obj → M.obj) (w z : M.obj) :=
  ∀ a, Small M a → M.mem w (v a) → M.mem z a

theorem supp_set (e t w : M.obj) (occ : ∃ a, Small M a ∧ M.mem w (read M t (read M e a))) :
    ∃ d, ∀ z, M.mem z d ↔ supp M (read M t ∘ read M e) w z := by
  obtain ⟨a,ha,hw⟩ := occ
  have h : IU823FO.D (base M) (fun z => ∀ x, M.mem x (hat M) →
      M.mem w (read M t (read M e x)) → M.mem z x) := by
    apply IU823FO.D.all
    exact ((V.last _).mem (V.const _)).imp (((V.const w).mem
      ((V.const t).rd ((V.const e).rd (V.last _)))).imp ((rootV M).up.mem (V.last _)))
  obtain ⟨d,hd⟩ := sep a h
  refine ⟨d,fun z => (hd z).trans ?_⟩
  simp only [mem_hat,supp,comp_apply]
  exact ⟨And.right,fun k => ⟨k a ha hw,k⟩⟩

theorem small_zero : Small M M.empty :=
  nums_small M _ fun w hw => (M.empty_spec w hw).elim

theorem small_one : Small M (M.singleton M.empty) :=
  nums_small M _ fun _ hw => ⟨0,((M.pair_spec _ _ _).mp hw).elim id id⟩

/-- A singleton is finite in the model's sense, with an explicit
bijection to the successor of zero. -/
theorem singleton_finite (z : M.obj) :
    ∃ n, M.mem n M.omega ∧ ∃ g, On M g (M.singleton z) (read M g) ∧
      (∀ a, M.mem a (M.singleton z) → M.mem (read M g a) n) ∧
      (∀ a b, M.mem a (M.singleton z) → M.mem b (M.singleton z) →
        read M g a = read M g b → a = b) ∧
      ∀ b, M.mem b n → ∃ a, M.mem a (M.singleton z) ∧ read M g a = b := by
  obtain ⟨g,h⟩ := graph_exists M (M.singleton z) (V.const M.empty)
  have k (x) (hx : M.mem x (M.singleton z)) : read M g x = M.empty := graph_read M h hx
  have s (a) (ha : M.mem a (M.singleton z)) : a = z :=
    ((M.pair_spec _ _ _).mp ha).elim id id
  have hz : M.mem z (M.singleton z) := (M.pair_spec _ _ _).mpr (.inl rfl)
  refine ⟨_,num_mem M 1,g,?_,fun a ha => ?_,fun a b ha hb _ => (s a ha).trans (s b hb).symm,?_⟩
  · exact fun w => (h w).trans (exists_congr fun x => and_congr_right fun hx => by rw [k x hx])
  · rw [k a ha]
    exact (succ_mem M M.empty _).mpr (.inr rfl)
  · intro b hb
    have eq := ((succ_mem M M.empty _).mp hb).resolve_left (M.empty_spec _)
    exact ⟨z,hz,(k _ hz).trans eq.symm⟩

/-- Arbitrarily large or nonstandard internally finite supports pose no
problem. Only finitely many distinct columns exist on fixed arity. -/
theorem closed_meets {ι : Type} [Finite ι] (s : ι → M.obj)
    (S : Set (Set ι)) (h : S ⊆ closed M s) : ⋂₀ S ∈ closed M s := by
  induction S, Set.toFinite S using Set.Finite.induction_on with
  | empty =>
    rw [sInter_empty]
    exact fun _ _ o _ _ => o
  | @insert a S _ _ ih =>
    rw [sInter_insert]
    exact fun u z o m c => m _ _ (h (mem_insert _ _) u z o m c)
      (ih (fun _ k => h (.inr k)) u z o m c)

theorem from_columns {ι : Type} {x y : ι → M.obj}
    (h : ∀ w, {i | M.mem w (x i)} ∈ closed M y) :
    closed M x ⊆ closed M y := by
  intro a ha
  exact ha _ (fun _ z _ _ _ => z) (fun _ _ o _ _ => o)
    (fun _ _ b d u z o m c => m _ _ (b u z o m c) (d u z o m c)) h

theorem supports_on {ι : Type} [Finite ι] (v : M.obj → M.obj)
    (loc : ∀ w a b, Small M a → Small M b → M.mem w (v a) →
      (∀ z, supp M v w z → (M.mem z a ↔ M.mem z b)) → M.mem w (v b))
    (single : ∀ z, M.sub z M.omega → ∃ w, (∃ a, Small M a ∧ M.mem w (v a)) ∧
      ∀ u, supp M v w u ↔ M.mem u (M.singleton z))
    (s : ι → M.obj) (hs : ∀ i, Small M (s i)) :
    closed M (v ∘ s) = closed M s := by
  have col (w : M.obj) (occ : ∃ a, Small M a ∧ M.mem w (v a)) (i) :
      M.mem w (v (s i)) ↔ ∀ z, supp M v w z → M.mem z (s i) := by
    obtain ⟨a,k,h⟩ := occ
    exact ⟨fun l _ e => e _ (hs i) l,fun e => loc _ _ _ k (hs i) h
      fun z f => iff_of_true (f _ k h) (e z f)⟩
  apply Subset.antisymm <;> apply from_columns
  · intro w
    by_cases occ : ∃ a, Small M a ∧ M.mem w (v a)
    · let T := (fun z => {i | M.mem z (s i)}) '' {z | supp M v w z}
      have eq : {i | M.mem w ((v ∘ s) i)} = ⋂₀ T := by
        ext i
        simp [T,sInter_image,col w occ]
      rw [eq]
      apply closed_meets
      rintro _ ⟨z,_,rfl⟩
      exact fun _ _ _ _ c => c z
    · rw [eq_empty_of_forall_notMem (show ∀ i, i ∉ {j | M.mem w ((v ∘ s) j)}
          from fun i k => occ ⟨_,hs i,k⟩)]
      exact fun _ z _ _ _ => z
  · intro z
    by_cases hz : M.sub z M.omega
    · obtain ⟨w,occ,e⟩ := single z hz
      have eq : {i | M.mem z (s i)} = {i | M.mem w ((v ∘ s) i)} := by
        ext i
        simp [col w occ,e,Sets.singleton,M.pair_spec]
      rw [eq]
      exact fun _ _ _ _ c => c w
    · have eq : {i | M.mem z (s i)} = ∅ := eq_empty_of_forall_notMem
        fun i h => hz ((M.power_spec _ _).mp ((hs i).1 z h))
      rw [eq]
      exact fun _ z' _ _ _ => z'

/-- Joint equality comparison is preserved on a shape-preserving copy. -/
theorem realize_on (v : M.obj → M.obj)
    (sh : ∀ t : J → M.obj, (∀ i, Small M (t i)) → closed M (v ∘ t) = closed M t)
    (r : Rule) {x y} (hx : Legal M x) (hy : Legal M y) :
    actual M r (upair M (v ∘ x)) = actual M r (upair M (v ∘ y)) ↔
      actual M r (upair M x) = actual M r (upair M y) := by
  apply key_transport M r hx.2 hy.2
  have eq : joint M (v ∘ x) (v ∘ y) = v ∘ joint M x y :=
    funext fun i => by cases i <;> rfl
  rw [eq]
  apply sh
  rintro (i|i)
  · exact hx.1 i
  · exact hy.1 i

theorem all_on_copy (e : M.obj) (he : injection M e (hat M) (space M))
    (sh : ∀ t : J → M.obj, (∀ i, Small M (t i)) →
      closed M (read M e ∘ t) = closed M t) (r : Rule) :
    ∃ g, On M g (pairs M (space M)) (actual M r) ∧
      ∃! s : Rule, ∀ p q, M.mem p (pairs M (hat M)) → M.mem q (pairs M (hat M)) →
        (read M g (onPair M e p) = read M g (onPair M e q) ↔ actual M s p = actual M s q) := by
  obtain ⟨g,h,k,_⟩ := all_graphs M (space M) r
  have eq (p q) (hp : M.mem p (pairs M (hat M))) (hq : M.mem q (pairs M (hat M))) :
      read M g (onPair M e p) = read M g (onPair M e q) ↔ actual M r p = actual M r q := by
    rw [k _ (mapped M he hp),k _ (mapped M he hq)]
    obtain ⟨x,hx,rfl⟩ := (literal M p).mp hp
    obtain ⟨y,hy,rfl⟩ := (literal M q).mp hq
    rw [onPair_eq,onPair_eq]
    exact realize_on M _ sh r hx hy
  refine ⟨g,h,r,eq,fun s hs => distinct_internal M ?_⟩
  intro x y hx hy
  have p := (literal M _).mpr ⟨x,hx,rfl⟩
  have q := (literal M _).mpr ⟨y,hy,rfl⟩
  exact (hs _ _ p q).symm.trans (eq _ _ p q)

/-- Noncollapse for arbitrary internal t. The two support facts refer to
the actual composite, and shape preservation is required only of e.
The singleton clause is the corresponding special case of the varying
unary list clause. -/
theorem no_collapse (t e : M.obj) (ht : injection M t (space M) (space M))
    (he : injection M e (hat M) (space M))
    (sh : ∀ x : J → M.obj, (∀ i, Small M (x i)) →
      closed M (read M e ∘ x) = closed M x)
    (loc : ∀ w a b, Small M a → Small M b → M.mem w (read M t (read M e a)) →
      (∀ z, supp M (read M t ∘ read M e) w z → (M.mem z a ↔ M.mem z b)) →
        M.mem w (read M t (read M e b)))
    (rich : (∃ a b, Small M a ∧ Small M b ∧ read M t (read M e a) ≠ read M t (read M e b)) →
      ∀ z, M.sub z M.omega → ∃ w, (∃ a, Small M a ∧ M.mem w (read M t (read M e a))) ∧
        ∀ u, supp M (read M t ∘ read M e) w u ↔ M.mem u (M.singleton z))
    (r s : Rule) :
    ((∀ p q, M.mem p (pairs M (space M)) → M.mem q (pairs M (space M)) →
      (actual M r (onPair M t p) = actual M r (onPair M t q) ↔
       actual M s (onPair M t p) = actual M s (onPair M t q))) → r = s) ∧
    ((∀ p q, M.mem p (pairs M (space M)) → M.mem q (pairs M (space M)) →
      (actual M r (onPair M t p) = actual M r (onPair M t q) ↔
       actual M s p = actual M s q)) → r = s) := by
  let v := read M t ∘ read M e
  have z := (mem_hat M _).mpr (small_zero M)
  have o := (mem_hat M _).mpr (small_one M)
  have ne : v M.empty ≠ v (M.singleton M.empty) :=
    fun h => zero_ne M (he.2.2 _ _ z o (ht.2.2 _ _ (he.2.1 _ z) (he.2.1 _ o) h))
  have k := rich ⟨_,_,small_zero M,small_one M,ne⟩
  have sy := supports_on M (ι:=J) v loc k
  have mem (x : Vec M) (hx : Legal M x) :
      M.mem (upair M (read M e ∘ x)) (pairs M (space M)) := by
    have a := mapped M he ((literal M _).mpr ⟨x,hx,rfl⟩)
    rw [onPair_eq] at a
    exact a
  constructor <;> intro H <;> apply distinct_internal M <;> intro x y hx hy <;>
    have a := H _ _ (mem x hx) (mem y hy) <;> rw [onPair_eq,onPair_eq] at a
  · exact (realize_on M v sy r hx hy).symm.trans (a.trans (realize_on M v sy s hx hy))
  · exact (realize_on M v sy r hx hy).symm.trans (a.trans (realize_on M _ sh s hx hy))

end IU322.Internal
