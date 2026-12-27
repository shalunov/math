import ClosedRows224
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open IU221FO IU222FO IU222FO.Dyadic
variable {I G a e J H b d T U f K L r : M.obj}
open IU823FO.Machine
variable {y w v i B : M.obj} {n m : N M}

def front (M : Model.{u}) (I e : M.obj) (n : N M) :=
  IU224.onSet M I fun z => serial M e z < n

theorem frontD {t : Γ → N M} (u : Num A t) :
    V A (fun x => front M I e (t x)) :=
  IU224.setV I ((Num.norm ((V.const e).rd (V.last _))).lt u.up.up)

theorem front_mem (i : M.obj) : M.mem i (front M I e n) ↔ M.mem i I ∧ serial M e i < n :=
  IU224.on_iff I (p:=fun z => serial M e z < n) (by unfold serial; fo) i

theorem front_head (q : Numbered M I e) (n : N M) : Head M I (front M I e n) := by
  obtain ⟨F,s,h,p⟩ := finite_preimage q n
  rw [M.ext (front M I e n) F (fun z => (front_mem z).trans (p z).symm)]
  exact ⟨s,h⟩

theorem front_erase (q : Numbered M I e) (hi : M.mem i I) (s : serial M e i = n) :
    erase M (front M I e (S n)) i = front M I e n := by
  apply M.ext
  intro j
  rw [erase_spec,front_mem,front_mem,ltS]
  exact ⟨fun ⟨⟨hj,l⟩,v⟩ => ⟨hj,l.resolve_left fun a => v
    (serial_unique q hj hi (a.trans s.symm))⟩,
    fun ⟨hj,l⟩ => ⟨⟨hj,.inr l⟩,fun a => (ne_of_lt l) (a.symm ▸ s)⟩⟩

theorem front_cofinal (e : M.obj) {F : M.obj} (h : Head M I F) :
    ∃ n, M.sub F (front M I e n) := by
  obtain ⟨s,k,g,p⟩ := h
  let t := fun j : N M => serial M e (read M g j.v)
  have bd (k : N M) : ∃ n, ∀ j, j < k → t j < n := by
    apply D.ind (r:=fun k => ∃ n, ∀ j, j < k → t j < n) _ ⟨0,fun j u => (lt0 j u).elim⟩ _ k
    · unfold t serial; fo
    rintro u ⟨n,v⟩
    refine ⟨plus (S (t u)) n,fun j l => ?_⟩
    rcases ltS.mp l with rfl|a
    · exact tll (next _) (leP _ _)
    exact tll (v j a) (leQ _ _)
  obtain ⟨n,u⟩ := bd k
  refine ⟨n,fun z hz => (front_mem z).mpr ⟨s z hz,?_⟩⟩
  obtain ⟨j,hj,rfl⟩ := (p z).mp hz
  exact u j hj

/-- One genuine representative per degree, hence an internal program roster
    for all possible noise tapes below each entry. Unoccupied serials are free. -/
theorem seeds (ad : AD M) (q : Numbered M I e) (dy : DegreesAt M I y) :
    ∃ B, ∀ i, M.mem i I → degree (IU821FO.entry M B (serial M e i)) = read M y i := by
  let P := fun n (x : Real M) => ∀ i, M.mem i I → serial M e i = n → degree x = read M y i
  have dp : ChoiceDef M P := by
    intro Γ A n x a b
    apply D.all
    apply D.imp ((V.last _).mem (V.const _))
    apply D.imp ((Num.norm ((V.const e).rd (V.last _))).eq a.up)
    exact (V.degree b.up).eq ((V.const y).rd (V.last _))
  have p (n) : ∃ x, P n x := by
    by_cases h : ∃ i, M.mem i I ∧ serial M e i = n
    · obtain ⟨i,hi,rfl⟩ := h
      obtain ⟨r,u⟩ := dy.2 i hi
      exact ⟨r,fun j hj s => by rw [serial_unique q hj hi s,u]⟩
    exact ⟨view M M.empty,fun i hi s => (h ⟨i,hi,s⟩).elim⟩
  obtain ⟨B,z⟩ := real_choice ad dp p
  exact ⟨B,fun i hi => z _ i hi rfl⟩

end Joined224
