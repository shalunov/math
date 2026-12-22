module
public import CharbonnelGrid14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel.Grid
variable {n N K:ℕ}
abbrev Key (n N:ℕ):=Fin (n+1) × Finset (Fin (n+1)) × Finset (Fin (n+1)) × (Fin n→Fin N)
abbrev Cell (n N:ℕ):=Fin (n+1)→Fin N
def axis (l:Fin (n+1)→Fin N→ℝ) (c:Cell n N) : Space (n+1):=fun j=>l j (c j)

theorem cap_map {α β:Type} [Fintype α] [Fintype β] [DecidableEq β] (f:α→β) (cap:∀b,Fintype.card {a//f a=b}≤K):
 Fintype.card α ≤ K * Fintype.card β := by
 classical
 let eqv:=Equiv.sigmaFiberEquiv f
 calc
  _ = Fintype.card ((b:β)×{a//f a=b}) := Fintype.card_congr eqv.symm
  _ = ∑b,Fintype.card {a//f a=b}:=Fintype.card_sigma
  _ ≤ ∑_b:β,K:=Finset.sum_le_sum fun b _=>cap b
  _ = _:=by simp [Nat.mul_comm]

/-- Dimension-saving incidence bound for an arbitrary set whose coordinate
box cuts have at most K connected pieces. No chart or rectifiability assumption. -/
theorem packed {A:Set (Space (n+1))} (l u:Fin (n+1)→Fin N→ℝ)
 (cap:∀i L R a b, PieceCover K (A∩face i L R a b))
 (apart:∀j, Pairwise (fun p q=>Disjoint (Icc (l j p) (u j p)) (Icc (l j q) (u j q))))
 (hit:∀c:Cell n N,(A∩Box (axis l c) (axis u c)).Nonempty)
 (av:∀(c:Cell n N) x,x∈A→¬∀j,x j=l j (c j) ∨ x j=u j (c j)) :
 N^(n+1) ≤ K*((n+1)*(2^(n+1)*(2^(n+1)*N^n))) := by
 classical
 choose f L R meet esc using fun c=>escape_face (hit c) (av c)
 let key (c:Cell n N):Key n N:=⟨f c,L c,R c,(f c).removeNth c⟩
 have lim (k:Key n N) : Fintype.card {c//key c=k}≤K:=by
   let T:={c//key c=k}
   by_cases h:Nonempty T
   swap
   · have :IsEmpty T:=not_nonempty_iff.mp h
     change Fintype.card T≤K
     simp
   let d:T:=Classical.choice h
   let i:=k.1
   have props (c:T):f c.val=i ∧ L c.val=k.2.1 ∧ R c.val=k.2.2.1 ∧ i.removeNth c.val=k.2.2.2:=by
     have p:=c.property
     change (f c.val,L c.val,R c.val,(f c.val).removeNth c.val)=k at p
     have pi:f c.val=i:=congrArg Prod.fst p
     exact ⟨pi,congrArg (fun a:Key n N=>a.2.1) p,congrArg (fun a:Key n N=>a.2.2.1) p,
       pi ▸ congrArg (fun a:Key n N=>a.2.2.2) p⟩
   have off (c e:T) {j} (ne:j≠i):c.val j=e.val j:=by
      obtain ⟨a,ha⟩:=Fin.exists_succAbove_eq ne
      rw [←ha];exact congrFun ((props c).2.2.2.trans (props e).2.2.2.symm) a
   let V:=A∩face i k.2.1 k.2.2.1 (axis l d.val) (axis u d.val)
   let W (c:T):Set (Space (n+1)) := {x|x i ∈ Icc (l i (c.val i)) (u i (c.val i))}
   have eV(c:T):A∩face (f c.val) (L c.val) (R c.val) (axis l c.val) (axis u c.val)=V:=by
     obtain ⟨fi,lc,rc,_⟩:=props c
     rw [fi,lc,rc];ext x;apply and_congr_right;intro _
     apply forall_congr';intro j;apply forall_congr';intro nj
     simp [axis,off c d nj]
   apply Many14.hit_cap (V:=V) (W:=W) (cap i _ _ _ _) (fun _=>isClosed_Icc.preimage (continuous_apply i))
   · intro c x hx hw
     have e:=esc c.val x ((eV c).symm ▸ hx)
     rw [(props c).1] at e
     have h':x i∈Ioo (l i (c.val i)) (u i (c.val i)):=e hw
     apply mem_interior_iff_mem_nhds.mpr
     exact Filter.mem_of_superset ((isOpen_Ioo.preimage (continuous_apply i)).mem_nhds h') (fun _ hz=>Ioo_subset_Icc_self hz)
   · intro c e ne
     have neq:c.val i≠e.val i:=by
       intro eq;apply ne;apply Subtype.ext;funext j;by_cases a:j=i;simpa [a] using eq;exact off c e a
     exact (apart i neq).preimage (fun x:Space (n+1)=>x i)
   · intro c;obtain ⟨z,hz,hi⟩:=meet c.val
     refine ⟨z,eV c ▸ hz,?_⟩
     change z i∈Icc (l i (c.val i)) (u i (c.val i));change z (f c.val)∈Icc (l (f c.val) (c.val (f c.val))) (u (f c.val) (c.val (f c.val))) at hi
     rwa [(props c).1] at hi
 simpa [Cell,Key] using cap_map key lim
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel.Grid
end
