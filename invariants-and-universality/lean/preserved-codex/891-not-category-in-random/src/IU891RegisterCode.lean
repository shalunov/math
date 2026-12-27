import IU891FairCover
import IU823Codes
import IU823WordsFO

/-! One bounded array of instructions, coded at the model's own length. -/
open IU823FO Classical InvariantsUniversality
open InvariantsUniversality.Internal884 (edge op_spec CodeAt MapOn Change)
open IU891.Cover
noncomputable section
namespace IU891.Simulation
universe u
attribute [local instance] IU891.ReverseZF.structureOf IU891.ReverseZF.zf
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {M : Model.{u}}

def entry (M : Model.{u}) (p : M.obj) (l : N M) (w : N M) :=
  ∃ t i y n : N M,
    M.mem (M.ordered l.v (M.ordered t.v (M.ordered i.v (M.ordered y.v n.v)))) p ∧
      w = cp t (cp i (cp y n))

def stored (M : Model.{u}) (p : M.obj) (l : N M) := pick 0 (entry M p l)

theorem stored_inside (M : Model.{u}) (p : M.obj) : Inside (stored M p) := by
  apply graph_exists
  unfold stored
  apply Num.pick
  unfold entry
  fd

theorem stack_bound {f : Fn M} (h : Inside f) {i n : N M} (e : i < n) :
    f i ≤ stack f n := by
  apply D.ind (r:=fun k => i < k → f i ≤ stack f k) _ (fun z => (lt0 _ z).elim) _ n e
  · obtain ⟨g,rfl⟩ := h.repr
    unfold stack
    fx
  intro k ih hk
  rw [stack_s h]
  rcases ltS.mp hk with rfl|u
  · exact cpL _ _
  · exact ll (ih u) (cpR _ _)

def binary (M : Model.{u}) (p : M.obj) (len : N M) := tab len (stored M p)
def width (code : N M) := S code

variable {p t i y n : M.obj} {len l : N M}

theorem stored_eq (g : Internal884.Graph p len.v Internal884.Instruction)
    (a b c d : N M)
    (e : edge p l.v (M.ordered a.v (M.ordered b.v (M.ordered c.v d.v)))) :
    stored M p l = cp a (cp b (cp c d)) := by
  apply pick_spec (p:=entry M p l) ⟨a,b,c,d,edge_mem.mp e,rfl⟩
  rintro w ⟨t,i,y,n,h,rfl⟩
  obtain ⟨h₁,h₂⟩ := op_inj (M:=M) (g.2.2 _ _ _ (edge_mem.mpr h) e)
  obtain ⟨h₃,h₄⟩ := op_inj (M:=M) h₂
  obtain ⟨h₅,h₆⟩ := op_inj (M:=M) h₄
  rw [N.ext h₁,N.ext h₃,N.ext h₅,N.ext h₆]

theorem fetch_spec (g : Internal884.Graph p len.v Internal884.Instruction)
    (e : CodeAt p l.v t i y n) :
    ∃ a b c d : N M, t = a.v ∧ i = b.v ∧ y = c.v ∧ n = d.v ∧
      l < lo (binary M p len) ∧ b < width (binary M p len) ∧
      look (binary M p len) l = cp a (cp b (cp c d)) := by
  obtain ⟨v,u,w,h,ht,hi,hy⟩ := e
  rw [op_spec.mp ht,op_spec.mp hi,op_spec.mp hy] at h
  obtain ⟨hl,t',i',y',n',u',w',h₁,h₂,h₃,h₄,hu,hw,hv⟩ := g.typed h
  rw [op_spec.mp hw,op_spec.mp hu] at hv
  obtain ⟨rfl,k⟩ := Internal884.op_inj (op_spec.mp hv)
  obtain ⟨rfl,k1⟩ := Internal884.op_inj k
  obtain ⟨rfl,rfl⟩ := Internal884.op_inj k1
  let a : N M := ⟨t,Internal884.nat_sub _ (Internal884.num_nat 5) _ h₁⟩
  let b : N M := ⟨i,h₂⟩
  let c : N M := ⟨y,h₃⟩
  let d : N M := ⟨n,h₄⟩
  have eq := stored_eq (l:=l) g a b c d h
  have bound := stack_bound (stored_inside M p) (i:=l) (n:=len) hl
  rw [eq] at bound
  refine ⟨a,b,c,d,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · rw [binary,lo_tab]; exact hl
  · exact ltS.mpr (ll (cpL _ _) (ll (cpR _ _) (ll bound (cpR _ _))))
  · exact (look_tab (stored_inside M p) hl).trans eq

end IU891.Simulation
