import IU13BSchema

/-! Uniform enumeration of the initial assignment at all eventually
constant binary inputs. Includes both binary expansions of a dyadic. -/
noncomputable section
namespace IU13B.Arith
open IU13B.First.Ground IUActualGroundForcing ZFSet IU13B.Tables Primrec

def endpoint (n : ℕ) : C := fun i => sample n.unpair.2 (min i n.unpair.1)

theorem is_endpoint (n : ℕ) : E (endpoint n) :=
  ⟨n.unpair.1,sample n.unpair.2 n.unpair.1,fun _ h => by simp [endpoint,min_eq_right h]⟩

theorem all_endpoints {x : C} (h : E x) : ∃ n, endpoint n = x := by
  obtain ⟨d,b,e⟩ := h
  refine ⟨Nat.pair d (pack (d+1) x).val,funext fun i => ?_⟩
  simp only [endpoint,Nat.unpair_pair]
  rw [trunc _ _ _ (Nat.lt_succ_of_le (min_le_right i d))]
  rcases le_total i d with l|l
  · rw [min_eq_left l]
  · rw [min_eq_right l,e _ le_rfl,e i l]

variable {s : Ground} {X : Type 1} {Γ : Env s X}

theorem endpoint_bit {a i : X → ℕ} (x : N Γ a) (y : N Γ i) :
    D Γ (fun w => endpoint (a w) (i w) = true) := by
  have h : Primrec₂ (fun a i : ℕ => min i a.unpair.1) :=
    nat_min.comp snd (fst.comp (unpair.comp fst))
  suffices D Γ (fun w => ∃ b, (a w).unpair.2 = b ∧
      ∃ k, min (i w) (a w).unpair.1 = k ∧ sample b k = true) by
    exact this.congr fun w => by simp [endpoint]
  apply exN
  apply D.and (right s x.n (lastN _))
  apply exN
  exact (prim2 h _ x.n.n y.n.n (lastN _)).and (bit (lastN _).n (lastN _))

theorem endpoint_mem (s : Ground) (sep : Separates s.M) (n : ℕ) :
    tape (endpoint n) ∈ s.M := by
  obtain ⟨φ,h,k⟩ := endpoint_bit (lastN (init s)).n (lastN _)
  obtain ⟨T,m,r⟩ := sep _ (IU13B.Factor.cons (params s) (s.nat n)) φ h _ s.U.omega_mem
  have eq : tape (endpoint n) = T := by
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      obtain ⟨i,rfl⟩ := mem_range.mp hz
      exact (r _ (s.nat i.val)).mpr ⟨mem_omegaSet i.val,(k ((⟨()⟩,n),i.val)).mpr i.property⟩
    · intro hz
      obtain ⟨l,t⟩ := (r _ (s.P.down m hz)).mp hz
      obtain ⟨i,rfl⟩ := mem_range.mp l
      exact (mem_tape i _).mpr ((k ((⟨()⟩,n),i)).mp t)
  rwa [eq]

theorem endpoint_value (s : Ground) (sep : Separates s.M) :
    Value s (fun n => tape (endpoint n)) := by
  refine ⟨endpoint_mem s sep,?_⟩
  intro X γ a z hx hz
  suffices D γ (fun w => ∀ i : ↥s.M, i.val ∈ z w ↔
      ∃ j, digit j = i.val ∧ endpoint (a w) j = true) by
    refine this.congr fun w => ?_
    have m : z w ∈ s.M := hz.choose_spec.2 w |>.1
    constructor
    · intro e
      apply ZFSet.ext
      intro b
      constructor
      · intro k
        obtain ⟨i,rfl⟩ := mem_range.mp k
        exact (e ⟨_,s.nat i.val⟩).mpr ⟨_,rfl,i.property⟩
      · intro k
        obtain ⟨i,l,r⟩ := (e ⟨_,s.P.down m k⟩).mp k
        exact mem_range.mpr ⟨⟨i,r⟩,l⟩
    · intro e i
      rw [← e,tape,mem_range]
      exact ⟨fun ⟨j,h⟩ => ⟨_,h,j.property⟩,fun ⟨j,h,k⟩ => ⟨⟨j,k⟩,h⟩⟩
  apply allO
  apply D.iff ((lastO _).mem hz.o)
  apply exN
  exact ((lastN _).t.eq (lastO γ).n).and (endpoint_bit hx.o.n (lastN _))

theorem enum_endpoints (s : Ground) (sep : Separates s.M) (rep : Replaces s.M) :
    Enumerated s.M endpoints := by
  let f (n : ℕ) := pair (tape (endpoint n)) (tape (sample 0))
  have h0 : sample 0 = fun _ => false := by funext i; simp [sample]
  refine ⟨f,?_,?_⟩
  · have t : PrimrecPred (fun n : ℕ => n = n) := Primrec.eq.comp Primrec.id Primrec.id
    apply image s sep rep t ((digits s Primrec.id).pair
      ((endpoint_value s sep).pair (samples s (Primrec.const 0))))
    intro z
    simp [seqCode,mem_range,f]
  · apply ZFSet.ext
    intro z
    constructor
    · intro m
      obtain ⟨n,rfl⟩ := mem_range.mp m
      exact mem_range.mpr ⟨⟨_,is_endpoint n⟩,by simp [f,h0]⟩
    · intro m
      obtain ⟨x,rfl⟩ := mem_range.mp m
      obtain ⟨n,e⟩ := all_endpoints x.property
      exact mem_range.mpr ⟨n,by simp [f,e,h0]⟩

end IU13B.Arith
