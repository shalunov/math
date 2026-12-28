import IU11121RowsRatioIncrease
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}

theorem child_ceiling (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    (ms : V.mem s T) (nd : Node V.toSets κ N s k)
    (tr : Truncation V κ N p T f b l) (mk : V.mem k l)
    (ceil : ∀ v, Child V.toSets κ N T s k v → number V (V.app f v) ≤ δ) :
    number V (V.app f s) ≤ δ := by
  obtain ⟨_,_,j,n,g,P,cell,nj,cr,pos⟩ := tree.2.2 _ ms
  obtain rfl := node_level nd nj
  have fm := finite_num V (arity_number sc κ nd.1)
  obtain ⟨F,sp⟩ := V.map_space (arity V.toSets κ N k) V.two
  obtain ⟨X,wt,ts⟩ := word_tickets std κ pos tr.2.2.2.1
  have pf : V.sub P F := fun _ l => (sp _).mpr (cr.2.2.2.2.1 _ l).1
  have fx := ticket_fin (fin_sub (finite_space fm sp) pf) (finite_num V tr.2.1) ts
  have th : TicketSet V F δ.val X := by
    intro z mz
    obtain ⟨v,i,ch,mi,rfl⟩ := (wt _).mp mz
    have le := ceil v ch
    rw [ProductSpace.N.sub,num_recover (tr.1.2 _ ch.1).1] at le
    exact ⟨_,_,pf _ ((pos _).mpr ⟨v,ch,rfl⟩),le _ mi,rfl⟩
  have ck := mask_self (k:=⟨k,nd.1⟩) sc cr
  have low := (local_equivalence std sc nd wt fx (finite_num V (tr.1.2 _ ms).1)
    tr.2.2.2.1 sp).mp (tr.2.2.2.2 _ _ _ _ _ ms cell mk) _ ck
  have bound := weight_bound fm sp δ.finite th cr.2.2.1
  rw [number_val] at bound
  exact cancel_pos_left (low.trans bound) (space_pos fm sp)

theorem heavy_child (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    (ms : V.mem s T) (nd : Node V.toSets κ N s k)
    (tr : Truncation V κ N p T f b l) (mk : V.mem k l) :
    ∃ v, Child V.toSets κ N T s k v ∧ number V (V.app f s) ≤ number V (V.app f v) := by
  by_contra! no
  obtain ⟨_,_,j,n,g,P,_,nj,cr,pos⟩ := tree.2.2 _ ms
  obtain rfl := node_level nd nj
  obtain ⟨w,mw⟩ := inhabited_of_ne cr.2.2.2.1
  obtain ⟨v,ch,_⟩ := (pos _).mp mw
  obtain ⟨d,eq⟩ := internal_gap (ge_one ((ProductSpace.N.nonneg _).trans_lt (no _ ch)))
  rw [add_comm] at eq
  have le := child_ceiling std sc tree ms nd tr mk (δ:=d) (by
    intro u cu
    have h := step_le.mpr (no u cu)
    rw [eq] at h
    exact le_of_add_le_add_right h)
  rw [eq] at le
  exact (plus_incr d ProductSpace.N.one_pos).not_ge le

end
end IU11121.Spectra.FreshRows
