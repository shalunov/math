import IU332Bits
open IU16410 IU823FO IU311Internal
noncomputable section
namespace IU332AD
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000

def Onto (M : Model.{u}) (A B f : M.obj) :=
  On M A f ∧ (∀ x, M.mem x A → M.mem (read M f x) B) ∧
    ∀ y, M.mem y B → ∃ x, M.mem x A ∧ read M f x = y

def decode (M : Model.{u}) (r : M.obj) :=
  cut M (Cantor M) fun x =>
    ∃ i : N M, ∀ k : N M, M.mem k.v x ↔ M.mem (cp i k).v r
def encode (M : Model.{u}) (p : M.obj) :=
  cut M M.omega fun v =>
    ∃ i k : N M, v = (cp i k).v ∧ M.mem k.v (read M p i.v)

theorem mem_decode (r x : M.obj) :
    M.mem x (decode M r) ↔ M.mem x (Cantor M) ∧
      ∃ i : N M, ∀ k : N M, M.mem k.v x ↔ M.mem (cp i k).v r :=
  mem_cut _ (by adfo) _
theorem mem_encode (p v : M.obj) :
    M.mem v (encode M p) ↔ M.mem v M.omega ∧
      ∃ i k : N M, v = (cp i k).v ∧ M.mem k.v (read M p i.v) :=
  mem_cut _ (by adfo) _
theorem enc_real (p : M.obj) : M.mem (encode M p) (Cantor M) :=
  (M.power_spec _ _).mpr fun v h => ((mem_encode _ v).mp h).1
theorem enc_bit (p : M.obj) (i k : N M) :
    M.mem (cp i k).v (encode M p) ↔ M.mem k.v (read M p i.v) := by
  rw [mem_encode]
  constructor
  · rintro ⟨_,j,l,e,h⟩
    obtain ⟨rfl,rfl⟩ := cp_inj (N.ext e)
    exact h
  · exact fun h => ⟨(cp i k).ok,i,k,rfl,h⟩

variable {s p : M.obj}
theorem unpad (hx : X M s) : ∃ q, Enum M q s := by
  obtain ⟨⟨f,_,hf⟩,g,_,_,hg⟩ := hx
  obtain ⟨q,on,eq⟩ := map_exists M.omega
    (f:=fun k => if M.mem (read M f k) s then read M f k else read M g M.empty)
    (by adfo)
  refine ⟨q,on,fun y => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨_,i,e⟩ := (hf y).mp h
    exact ⟨i,by rw [eq _ i.ok,e,ite_eq_left h]⟩
  · rintro ⟨i,rfl⟩
    rw [eq _ i.ok]
    split
    · assumption
    · exact hg _ M.infinity.1.1

theorem round_trip (hs : X M s) (e : Enum M p s) : decode M (encode M p) = s := by
  apply M.ext
  intro x
  rw [mem_decode]
  constructor
  · rintro ⟨hx,i,bits⟩
    apply (e.2 _).mpr
    refine ⟨i,M.ext _ _ fun z => ?_⟩
    have sub := hs.1.sub _ ((e.2 _).mpr ⟨i,rfl⟩)
    by_cases h : M.mem z M.omega
    · exact ((bits ⟨z,h⟩).trans (enc_bit _ _ _)).symm
    · exact iff_of_false (fun m => h ((M.power_spec _ _).mp sub z m)) (fun m => h ((M.power_spec _ _).mp hx _ m))
  · intro hx
    obtain ⟨i,rfl⟩ := (e.2 _).mp hx
    exact ⟨hs.1.sub _ hx,i,fun k => (enc_bit _ _ k).symm⟩

theorem cantor_onto_X (M : Model.{u}) : ∃ π, Onto M (Cantor M) (XS M) π := by
  have definable {Γ : Type u} {A : Ctx M Γ} {a : Γ → M.obj} (h : V A a) :
      V A fun t => decode M (a t) := by
    unfold decode; adfo
    exact h.up.up.up
  obtain ⟨π,on,eq⟩ := map_exists (Cantor M)
    (f:=fun r => if X M (decode M r) then decode M r else chain (0 : N M) 0)
    (by repeat' first | with_reducible apply definable | adstep)
  refine ⟨π,on,fun r hr => ?_,fun y hy => ?_⟩
  · rw [eq _ hr,memXS]
    split
    · assumption
    · exact chain_X _ _
  · have x := (memXS _ _).mp hy
    obtain ⟨q,k⟩ := unpad x
    exact ⟨_,enc_real q,by rw [eq _ (enc_real q),round_trip x k,ite_eq_left x]⟩

end IU332AD
