import IU882CoinOpen
open IU823FO IU16410 IU882 IU821FO Classical
noncomputable section
namespace IU882.Coin
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2200000
set_option maxRecDepth 4200
variable {Γ : Type u} {A : Ctx M Γ} {a b c d : Γ → N M} {r t : Γ → Real M}
variable {P T : Real M → Prop} {B x y z : Real M} {j k m n w : N M}

def exchange (m : N M) (x y : Real M) :=
  tape (fun i => if i < m then bit x i else bit y i)

theorem formExchange (m : N M) (u : RV A r) (v : RV A t) :
    RV A (fun i => exchange m (r i) (t i)) := by
  let i := Num.norm (V.last A)
  exact FnV.tape (t:=fun a i => if i < m then bit (r a) i else bit (t a) i)
    (Num.cond (i.lt (Num.const _)) (bitD u.up i) (bitD v.up i))

theorem exchange_bit (m : N M) (x y : Real M) (i : N M) :
    bit (exchange m x y) i = if i < m then bit x i else bit y i := by
  have h : Inside (fun i => if i < m then bit x i else bit y i) := by
    apply graph_exists; jl
  rw [exchange,h.bit_tape]
  split <;> exact bit_bool _ _

theorem exchange_left (m : N M) (x y : Real M) : Agree (exchange m x y) x m :=
  fun i h => by rw [exchange_bit,ite_eq_left h]

theorem exchange_right (m : N M) (x y : Real M) : E0 (exchange m x y) y :=
  ⟨m,fun i h => by rw [exchange_bit,ite_eq_right (nlt h)]⟩

theorem exchange_near {u v : Real M} (m : N M) (p : Agree x u n) (q : Agree y v n) :
    Agree (exchange m x y) (exchange m u v) n := by
  intro i h
  rw [exchange_bit,exchange_bit,p i h,q i h]

def shuffle (m : N M) (z : Real M) :=
  join (exchange m (evenPart z) (oddPart z)) (exchange m (oddPart z) (evenPart z))

theorem return_left (m : N M) (x y : Real M) :
    exchange m (exchange m x y) (exchange m y x) = x := by
  apply Real.by_bit; intro i
  simp only [exchange_bit]; split <;> rfl

theorem shuffle_twice (m : N M) (z : Real M) : shuffle m (shuffle m z) = z := by
  unfold shuffle
  rw [(Baire.parts _ _).1,(Baire.parts _ _).2,return_left,return_left,interleave_split]

theorem shuffle_near (m : N M) (p : Agree x y (ev n)) :
    Agree (shuffle m x) (shuffle m y) (ev n) :=
  pair_agree (exchange_near m (even_agree p).1 (even_agree p).2)
    (exchange_near m (even_agree p).2 (even_agree p).1)

def probe (m : N M) (z : Real M) := exchange m (evenPart z) (oddPart z)
def mirror (m : N M) (z : Real M) := exchange m (oddPart z) (evenPart z)
def record (m n w : N M) := cp (Cyl (probe m (unword w)) n) (Cyl (mirror m (unword w)) n)

theorem probeD (m : N M) (u : RV A r) : RV A (fun i => probe m (r i)) :=
  formExchange m (Baire.dEven u) (Baire.dOdd u)

theorem record_in (m n : N M) : Inside (record m n) := by
  let x := unwordD (Num.norm (V.root M))
  exact graph_exists ((cylD (probeD m x) (Num.const _)).cp
    (cylD (formExchange m (Baire.dOdd x) (Baire.dEven x)) (Num.const _)))

theorem agree_of_cyl (h : Cyl x n = Cyl y n) : Agree x y n :=
  agreeCyl (by rw [h]; exact own _ _)

theorem record_inj {v : N M} (a : Level (ev n) w) (b : Level (ev n) v)
    (e : record m n w = record m n v) : w = v := by
  have s := cp_inj e
  have t := shuffle_near m (pair_agree (agree_of_cyl s.1) (agree_of_cyl s.2))
  change Agree (shuffle m (shuffle m (unword w))) (shuffle m (shuffle m (unword v))) (ev n) at t
  rw [shuffle_twice,shuffle_twice] at t
  obtain ⟨x,rfl⟩ := a
  obtain ⟨y,rfl⟩ := b
  exact (cyl_eq (agreeCyl (unword_cyl _))).trans
    ((cyl_eq t).trans (cyl_eq (agreeCyl (unword_cyl _))).symm)

theorem probe_near (m : N M) (h : Agree x y (ev n)) :
    Agree (probe m x) (probe m y) n :=
  exchange_near m (even_agree h).1 (even_agree h).2

theorem probe_bound (m n : N M) (h : Bound B k) :
    stretch (size (fun z => stage B k n (probe m z)) (ev n)) k ≤ pow (ev n) := by
  have a : Region M (fun z => stage B k n (probe m z)) :=
    fun u => stageR _ _ _ (probeD _ u)
  have e : size (fun z => stage B k n (probe m z)) (ev n) ≤ stretch (charge B k n) n := by
    apply (size_card a (ev n)).le (copy_count (hit_pred _ _ _) (hit_count _ _ _) _)
      (record_in m n)
    · rintro _ ⟨z,rfl,d⟩
      exact ⟨_,_,rfl,⟨_,rfl,stageL _ _ _ _ _ (probe_near m (agreeCyl (unword_cyl _))) d⟩,
        ⟨_,rfl⟩⟩
    · rintro _ _ ⟨x,rfl,_⟩ ⟨y,rfl,_⟩
      exact record_inj ⟨x,rfl⟩ ⟨y,rfl⟩
  apply ll (stretch_mono _ e)
  rw [stretch_swap,ev,pow_add]
  exact stretch_mono _ ((bound_iff _ _).mp h n)
end IU882.Coin
