import IUFixedCalculus
import IUFixedCut

/-!
# Evaluation of the rational queries at a raw tree

Partial graphs may give different values off the true cylinder codes.
The induction establishes the exact cut on every genuine cylinder.
-/

set_option autoImplicit false
noncomputable section
namespace IU1082.Conventional.Calculus
open IUActualGroundForcing IUActualGroundForcing.Membership ZFSet Mass
open InvariantsUniversality.JPCube (Cantor fairHaar)

theorem right {D x y : Z} (tr : D.IsTransitive) (h : pair x y ∈ D) : y ∈ D :=
  tr.mem_trans (mem_pair.mpr (.inr rfl)) (tr.mem_trans (mem_pair.mpr (.inr rfl)) h)

theorem not_bit (x y : Z) : pair x y ∉ ZFSet.omega := by
  intro he
  rw [omega_eq_nat_range] at he
  obtain ⟨n,h⟩ := mem_range.mp he
  cases n with
  | zero =>
    have hm : ({x} : Z) ∈ nat 0 := h.symm ▸ (mem_insert _ _ : ({x} : Z) ∈ pair x y)
    simp [nat] at hm
  | succ k =>
    have hm : (∅ : Z) ∈ nat (k+1) := by
      rw [← Ordinal.toZFSet_zero,nat,Ordinal.toZFSet_mem_toZFSet_iff]
      simp
    rw [h,ZFSet.pair,mem_insert_iff,mem_singleton] at hm
    rcases hm with e | e
    · exact notMem_empty x (e.symm ▸ mem_singleton.mpr rfl)
    · exact notMem_empty x (e.symm ▸ mem_insert x {y})

theorem frac_inj {q r : Frac} (h : q.code = r.code) : q = r := by
  obtain ⟨ha,hb⟩ := pair_inj.mp h
  cases q
  cases r
  cases nat_injective ha
  cases nat_injective hb
  rfl

def Correct (y : Z) (U : Set Cantor) : Prop :=
  ∀ {n : ℕ} (s : Fin n → Bool) (q : Frac), pair (nat (Dyadic.number s)) q.code ∈ y ↔
    Below (probability U s) q

namespace Setup
variable {M : Z} {a : Data Z} (S : Setup M a)

theorem grow {F G x y : Z} (h : a.Step F x y) (sub : F ⊆ G) : a.Step G x y := by
  rcases h with h | ⟨t,ht,v,hv,e,hf,row⟩ | ⟨g,hg,f,hf,e,hsub,all,row⟩
  · exact .inl h
  · exact .inr (.inl ⟨t,ht,v,hv,e,sub hf,row⟩)
  · exact .inr (.inr ⟨g,hg,f,hf,e,fun _ hx => sub (hsub _ hx),all,row⟩)

theorem valid (a : Data Z) : a.Valid a.full := by
  intro e he
  obtain ⟨F,hF,h⟩ := mem_sUnion.mp he
  obtain ⟨x,hx,y,hy,eq,s⟩ := (mem_sep.mp hF).2 _ h
  exact ⟨x,hx,y,hy,eq,grow s (fun _ hf => mem_sUnion.mpr ⟨F,hF,hf⟩)⟩

theorem entry {x y} (h : pair x y ∈ a.full) : x ∈ a.D ∧ y ∈ a.Y ∧ a.Step a.full x y := by
  obtain ⟨u,hu,v,hv,e,s⟩ := valid a _ h
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  exact ⟨hu,hv,s⟩

include S

theorem fullK : a.full ∈ a.K := by
  apply (S.graphs _ S.full_mem).mpr
  intro z hz
  obtain ⟨x,hx,y,hy,rfl,_⟩ := valid a _ hz
  exact pair_mem_prod.mpr ⟨hx,hy⟩

theorem add {x y} (hx : x ∈ a.D) (hy : y ∈ a.Y) (step : a.Step a.full x y) :
    pair x y ∈ a.full := by
  let f := a.full ∪ ({pair x y} : Z)
  have sub : a.full ⊆ f := fun {_} he => mem_union.mpr (.inl he)
  have hf : f ∈ M := S.ops.union S.full_mem (S.ops.singleton
    (S.ops.pair (S.ops.transitive.mem_trans hx S.memD) (S.ops.transitive.mem_trans hy S.memY)))
  have vf : a.Valid f := by
    intro e he
    rcases mem_union.mp he with old | fresh
    · obtain ⟨b,hb,c,hc,rfl,s⟩ := valid a _ old
      exact ⟨b,hb,c,hc,rfl,grow s sub⟩
    · exact ⟨x,hx,y,hy,mem_singleton.mp fresh,grow step sub⟩
  have fk : f ∈ a.K := by
    apply (S.graphs _ hf).mpr
    intro e he
    obtain ⟨b,hb,c,hc,rfl,_⟩ := vf _ he
    exact pair_mem_prod.mpr ⟨hb,hc⟩
  exact mem_sUnion.mpr ⟨f,mem_sep.mpr ⟨fk,vf⟩,mem_union.mpr (.inr (mem_singleton.mpr rfl))⟩

theorem total (c : Code) (hc : c.raw ∈ a.D) : ∃ y, pair c.raw y ∈ a.full := by
  induction c with
  | bit n =>
    obtain ⟨y,hy,row⟩ := S.bitRow (S.wn n)
    exact ⟨y,S.add hc hy (.inl ⟨S.wn n,row⟩)⟩
  | neg c ih =>
    have ht : c.raw ∈ a.D := right S.tr hc
    obtain ⟨v,hv⟩ := ih ht
    have vy := (entry hv).2.1
    obtain ⟨y,hy,row⟩ := S.negRow vy
    exact ⟨y,S.add hc hy (.inr (.inl ⟨_,ht,v,vy,by rw [S.z,Code.raw],hv,row⟩))⟩
  | join s ih =>
    have hg : graph (fun i => (s i).raw) ∈ a.D := right S.tr hc
    obtain ⟨y,hy,row⟩ := S.joinRow hg
    refine ⟨y,S.add hc hy (.inr (.inr ⟨_,hg,_,S.fullK,by rw [S.o,Code.raw],fun _ h => h,?_,row⟩))⟩
    intro i hi
    obtain ⟨j,rfl⟩ := S.index hi
    have he := (mem_graph (fun i => (s i).raw) j _).mpr rfl
    have ht := right S.tr (S.tr.mem_trans he hg)
    obtain ⟨v,hv⟩ := ih j ht
    exact ⟨_,ht,v,(entry hv).2.1,he,hv⟩

theorem code_zero (q : Frac) : q.code = a.q0 ↔ q = Mass.zero := by
  rw [S.q0]
  exact ⟨frac_inj,fun h => congrArg Frac.code h⟩

theorem bit_correct (i : ℕ) {y} (e : a.Row y (a.Bit (nat i))) : Correct y (Code.bit i).denote := by
  intro n s q
  have above : (∃ x ∈ a.w, ∃ j ∈ a.w,
      pair (pair x j) (nat (Dyadic.number s)) ∈ a.P ∧ nat i ∉ x ∧ pair q.code (pair a.q1 a.q0) ∈ a.T)
      ↔ ¬ i < n ∧ pair q.code (pair a.q1 a.q0) ∈ a.T := by
    have lt : nat i ∈ nat n ↔ i < n := by
      rw [nat,nat,Ordinal.toZFSet_mem_toZFSet_iff,Nat.cast_lt]
    constructor
    · rintro ⟨x,hx,j,hj,hp,ne,r⟩
      obtain ⟨l,rfl⟩ := S.index hx
      obtain ⟨k,rfl⟩ := S.index hj
      have eq := Nat.pair_eq_pair.mp ((S.P _ _ _).mp hp)
      obtain rfl := eq.1
      exact ⟨mt lt.mpr ne,r⟩
    · rintro ⟨ne,r⟩
      exact ⟨_,S.wn n,_,S.wn (Encodable.encode (List.ofFn s)),(S.P _ _ _).mpr rfl,mt lt.mp ne,r⟩
  have ho : unit.val = 1 := by norm_num [unit,Frac.val]
  have hz : origin.val = 0 := Mass.zero_val
  rw [e _ (S.wn _) _ (S.frac q),Data.Bit,above,S.code_zero,S.H,S.q1,S.q0,S.T,S.T,ho,hz,
    Below,Mass.bit]
  apply or_congr Iff.rfl
  by_cases h : i < n
  · cases hb : s ⟨i,h⟩ <;> simp [h,hb] <;> first | (constructor <;> intro ht <;> linarith) | linarith [Mass.frac_nonneg q]
  · simp [h]
    constructor <;> intro hq <;> linarith

theorem neg_correct (c : Code) {v y} (hv : Correct v c.denote) (e : a.Row y (a.Neg v)) :
    Correct y c.neg.denote := by
  intro n s q
  rw [e _ (S.wn _) _ (S.frac q),Data.Neg,S.code_zero,Code.denote,
    Mass.complement c.measurable,Mass.neg_iff _ (Mass.nonneg _ _) (Mass.le_one _ _)]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨r,hr,hq,hn⟩
    obtain ⟨u,rfl⟩ := (S.Q _).mp hr
    exact ⟨u,(S.A _ _).mp hq,mt (hv s u).mpr hn⟩
  · rintro ⟨r,hq,hn⟩
    exact ⟨_,S.frac r,(S.A _ _).mpr hq,mt (hv s r).mp hn⟩

end Setup
end IU1082.Conventional.Calculus
