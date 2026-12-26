import IU863Graphs
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option maxRecDepth 3300

open IU823FO Classical
namespace IU863
universe u
variable {M : Model.{u}}
noncomputable section

open IU16410

theorem AE.mono {P Q : Real M → Prop} (h : AE P)
    (imp : ∀ r, P r → Q r) : AE Q := by
  intro k
  obtain ⟨l,b,hl,hb,w,c⟩ := h k
  exact ⟨l,b,hl,hb,w,fun r hr => c r (fun hp => hr (imp r hp))⟩

def rem (L n : N M) := iter L (fun _ x => pred x) n

theorem pow_zero : pow2 (M:=M) 0 = 1 :=
  iter_zero _ (s:=fun _ t => plus t t) (fun _ d => d.add d)
theorem pow_step (n : N M) : pow2 (S n) = plus (pow2 n) (pow2 n) :=
  iter_succ _ (s:=fun _ t => plus t t) (fun _ d => d.add d) _
theorem rem_zero (L : N M) : rem L 0 = L :=
  iter_zero _ (s:=fun _ t => pred t) (fun _ d => d.pred)
theorem rem_step (L n : N M) : rem L (S n) = pred (rem L n) :=
  iter_succ _ (s:=fun _ t => pred t) (fun _ d => d.pred) _

theorem stepCost {l : Fn M} (hl : Inside l) (k L : N M) :
    Step (M:=M) (fun i t => plus t (pow2 (plus k (rem L (l i))))) := by
  obtain ⟨g,rfl⟩ := hl.repr
  intro Γ A i j u v
  unfold pow2 rem; fx
theorem cost_zero {l : Fn M} (hl : Inside l) (k L : N M) :
    cost l k 0 L = 0 := iter_zero _ (stepCost hl k L)
theorem cost_step {l : Fn M} (hl : Inside l) (k m L : N M) :
    cost l k (S m) L = plus (cost l k m L) (pow2 (plus k (rem L (l m)))) :=
  iter_succ _ (stepCost hl k L) _

/-- Prefix containment in the cylinder indexed by i in two actual tables. -/
def cylinder (M : Model.{u}) (a b : M.obj) (i : N M) (r : Real M) :=
  ∀ j, j < val M a i → bit r j = bit (tape (fun t => val M b (cp i t))) j

theorem cylinder_iff (a b : M.obj) (i : N M) (r : Real M) :
    cylinder M a b i r ↔ ∀ j, j < val M a i →
      bit r j = if val M b (cp i j) = 0 then 0 else 1 := by
  have d : Inside (fun t => val M b (cp i t)) := by apply graph_exists; fd
  unfold cylinder
  simp only [d.bit_tape,IU823FO.bool]

/-- All the integer sums for the first m cylinders, at any common
    refinement L, must respect the budget 2^(-k). -/
def Budget (M : Model.{u}) (a : M.obj) (k : N M) : Prop :=
  ∀ m L, (∀ i, i < m → val M a i ≤ L) → cost (val M a) k m L ≤ pow2 L

def Cover (M : Model.{u}) (a b : M.obj) (k : N M) (P : Real M → Prop) : Prop :=
  Graph (val M a) a ∧ Graph (val M b) b ∧ Budget M a k ∧
    ∀ r, ¬ P r → ∃ i, cylinder M a b i r

theorem ae_iff_coded (P : Real M → Prop) :
    AE P ↔ ∀ k : N M, ∃ a b, Cover M a b k P := by
  constructor
  · intro h k
    obtain ⟨l,t,⟨a,ha⟩,⟨b,hb⟩,w,u⟩ := h k
    refine ⟨a,b,by rwa [ha.fun_eq],by rwa [hb.fun_eq],?_,?_⟩
    · unfold Budget; rwa [ha.fun_eq]
    · intro r hr
      obtain ⟨i,v⟩ := u r hr
      exact ⟨i,(cylinder_iff _ _ _ _).mpr (by rwa [ha.fun_eq,hb.fun_eq])⟩
  · intro h k
    obtain ⟨a,b,ha,hb,w,u⟩ := h k
    refine ⟨_,_,⟨_,ha⟩,⟨_,hb⟩,w,fun r hr => ?_⟩
    obtain ⟨i,v⟩ := u r hr
    exact ⟨_,(cylinder_iff _ _ _ _).mp v⟩

theorem assoc (a b c : N M) : plus (plus a b) c = plus a (plus b c) := by
  apply D.ind (r:=fun c => plus (plus a b) c = plus a (plus b c)) _ _ _ c
  · fd
  · simp
  · intro i ih; rw [ps,ps,ps,ih]

theorem rem_grow {i L : N M} (hi : i < L) (e : plus (rem L i) i = L) :
    rem L i = S (rem L (S i)) := by
  rw [rem_step]
  rcases casesN (rem L i) with h|⟨j,h⟩
  · rw [h,zp] at e
    exact (ne_of_lt hi e).elim
  · rw [h,pred_s]

theorem rem_spec {i L : N M} (h : i ≤ L) : plus (rem L i) i = L := by
  apply D.ind (r:=fun j => j ≤ L → plus (rem L j) j = L) _ _ _ i h
  · unfold rem; fx
  · intro _; rw [p0,rem_zero]
  · intro j ih e
    have u := ih (.inr (Sle.mp e))
    rw [rem_grow (Sle.mp e) u,sp] at u
    rw [ps]; exact u

theorem rem_cancel {k i L : N M} (h : plus k i ≤ L) :
    plus k (rem L (plus k i)) = rem L i := by
  apply cancel (a:=i)
  rw [← assoc,comm i k,comm (plus k i),rem_spec h,comm i,rem_spec (ll (leQ _ _) h)]

def lengths (k : N M) (i : N M) := plus k (S i)

theorem lengths_inside (k : N M) : Inside (lengths k) := by
  apply graph_exists; unfold lengths; fd

theorem series_identity {k m L : N M} (h : plus k m ≤ L) :
    plus (cost (lengths k) k m L) (pow2 (rem L m)) = pow2 L := by
  apply D.ind (r:=fun i => plus k i ≤ L →
    plus (cost (lengths k) k i L) (pow2 (rem L i)) = pow2 L) _ _ _ m h
  · unfold cost lengths pow2 rem; fx
  · intro _; rw [cost_zero (lengths_inside _),rem_zero,zp]
  · intro i ih e
    have pre := ih (ll (monoR _ (.inr (next i))) e)
    have l := Sle.mp (ll (leQ k (S i)) e)
    rw [rem_grow l (rem_spec (.inr l)),pow_step] at pre
    rw [cost_step (lengths_inside _)]
    change plus (plus _ (pow2 (plus k (rem L (plus k (S i)))))) _ = _
    rw [rem_cancel e,assoc]; exact pre

theorem geometric (k m L : N M) (h : ∀ i, i < m → lengths k i ≤ L) :
    cost (lengths k) k m L ≤ pow2 L := by
  rcases casesN m with rfl|⟨j,rfl⟩
  · rw [cost_zero (lengths_inside _)]; exact zle _
  · exact ll (leP _ _) (.inl (series_identity (k:=k) (m:=S j) (h _ (next j))))

/-- Any internal enumeration of bit tapes is covered by the cylinders
    of lengths k + i + 1, including nonstandard cylinder indices. -/
theorem null_roster {P : Real M → Prop} (b : Fn M) (hb : Inside b)
    (covers : ∀ r, ¬ P r → ∃ i, ∀ j, bit r j = b (cp i j)) : AE P := by
  intro k
  refine ⟨_,_,lengths_inside k,hb,geometric k,fun r hr => ?_⟩
  obtain ⟨i,hi⟩ := covers r hr
  refine ⟨i,fun j _ => ?_⟩
  rw [← hi]; exact (bit_bool _ _).symm

end
end IU863
