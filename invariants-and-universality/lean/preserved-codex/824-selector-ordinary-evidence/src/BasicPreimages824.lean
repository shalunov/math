import Unary824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
open IU16410
namespace Brief824.Word
open Indexed UnionCode
universe u
variable {M : Sets.{u}} (h : ZF M)

def realMap (M : Sets.{u}) (f : M.obj) :=
  ∃ C, (∀ x, M.mem x C ↔ real M x) ∧ M.Map f C C

theorem image {f x : M.obj} (mf : realMap M f) (rx : real M x) : real M (M.app f x) := by
  obtain ⟨C,c,m⟩ := mf
  exact (c _).mp (m.2 _ ((c _).mpr rx)).1

/-- One real codes every basic preimage. The code has only one input,
and the numbering of finite strings is fixed independently of f. -/
def allBasic (f : M.obj) :=
  realMap M f ∧ ∃ q, unary h q ∧ ∀ x, real M x → ∀ i,
    (accepts (decode h q) x M.empty i ↔ cylinder h (M.app f x) i)

theorem allBasic_iff (f : M.obj) : allBasic h f ↔ codedMap M f := by
  constructor
  · rintro ⟨mf,q,uq,a⟩
    obtain ⟨p,cp,e⟩ := compile h (stored_decode h uq.1.1.1) uq.1.1.2
    obtain ⟨b,cb,ev⟩ := anyOf h cp (Indexed.flip h (pos_rel h))
    refine ⟨mf,b,cb,?_⟩
    intro x j rx nj
    let k : O M := ⟨j,nj⟩
    change onBit M (M.app f x) k ↔ eval M b x x k.val
    rw [bit_cover h (image mf rx),ev _ _ rx rx]
    apply exists_congr
    intro i
    refine and_congr Iff.rfl ((a x rx i).symm.trans (Iff.trans ?_ ((e x x rx rx).2 i)))
    unfold accepts
    apply exists_congr
    intro V
    refine and_congr (and_congr Iff.rfl (forall_congr' fun l => iff_congr Iff.rfl ?_)) Iff.rfl
    have no : ∀ y, ¬∃ j, (decode h q).Y l j ∧ onBit M y j :=
      fun _ ⟨j,m,_⟩ => uq.2 l j m
    simp only [clause,no,false_or]
  · rintro ⟨mf,p,hp,a⟩
    obtain ⟨b,cb,e⟩ := conjunction h hp (pos_rel h) (neg_rel h)
    obtain ⟨q,uq,d⟩ := one_input h cb
    refine ⟨mf,q,uq,?_⟩
    intro x rx i
    have eq : onBit M (M.app f x) = (fun j : O M => eval M p x x j.val) :=
      funext fun j => propext (a x j.val rx j.property)
    rw [d _ rx,e _ _ rx rx,cylinder,eq]

theorem basic_exact {f : M.obj} (b : codedMap M f) :
    ∃ q, unary h q ∧
      (∀ n s, nat M n → M.Map s n M.two → ∃ i, ∀ x, real M x →
        (accepts (decode h q) x M.empty i ↔ begins M (M.app f x) n s)) ∧
      (∀ i, ∃ n s, nat M n ∧ M.Map s n M.two ∧ ∀ x, real M x →
        (accepts (decode h q) x M.empty i ↔ begins M (M.app f x) n s)) := by
  obtain ⟨mf,q,uq,a⟩ := (allBasic_iff h f).mpr b
  refine ⟨q,uq,?_,?_⟩
  · intro n s nn ms
    obtain ⟨i,e⟩ := every_prefix h nn ms
    exact ⟨i,fun x rx => (a x rx i).trans (e _ (image mf rx))⟩
  · intro i
    obtain ⟨n,s,nn,ms,e⟩ := only_prefix h i
    exact ⟨n,s,nn,ms,fun x rx => (a x rx i).trans (e _ (image mf rx))⟩
end Brief824.Word
