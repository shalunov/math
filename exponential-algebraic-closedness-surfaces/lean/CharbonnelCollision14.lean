module
public import CharbonnelRows14
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel.Rows
set_option linter.unusedSectionVars false
variable {X:Type} [TopologicalSpace X] {k K:ℕ}
def atLeast (D:Set (X×ℝ)) (k:ℕ):Set X:={x|∃v:Fin k→ℝ,row D x v}
def gapSet (D:Set (X×ℝ)):Set (X×ℝ):={p|∃a b,(p.1,a)∈D ∧ (p.1,b)∈D ∧ a<b ∧ p.2=b-a}
def gapBad (D:Set (X×ℝ)):Set X:={x|(x,(0:ℝ))∈closure (gapSet D)}

theorem exact_of_max {D:Set (X×ℝ)} {x:X} {v:Fin k→ℝ} (hv:row D x v) (no:x∉atLeast D (k+1)):
 exactRow D x v:=by
 classical
 refine ⟨hv.1,Set.Subset.antisymm (by rintro _ ⟨i,rfl⟩;exact hv.2 i) ?_⟩
 intro t ht;by_contra nt
 let F:=Finset.univ.image v
 have nf:t∉F:=by simpa [F] using nt
 let G:=insert t F
 have cg:G.card=k+1:=by simp [G,nf,F,Finset.card_image_of_injective _ hv.1.injective]
 let w:=G.orderEmbOfFin cg
 apply no;refine ⟨w,w.strictMono,?_⟩
 intro i
 have h:w i∈G:=G.orderEmbOfFin_mem cg i
 rcases Finset.mem_insert.mp h with eq|old
 · rw [eq];exact ht
 obtain ⟨j,_,e⟩:=Finset.mem_image.mp old;rw [←e];exact hv.2 _

theorem bad_of_separation {D:Set (X×ℝ)} {U:Set X} (op:IsOpen U) {δ:ℝ} (pos:0<δ)
 (sep:∀x∈U,∀a b,(x,a)∈D→(x,b)∈D→a<b→δ≤b-a):Disjoint U (gapBad D):=by
 apply Set.disjoint_left.mpr;intro x hx hbad
 obtain ⟨⟨y,t⟩,⟨hy,ht⟩,a,b,ha,hb,lt,e⟩:=_root_.mem_closure_iff.mp hbad (U×ˢIio δ)
    (op.prod isOpen_Iio) ⟨hx,pos⟩
 exact (sep y hy a b ha hb lt).not_gt (e ▸ ht)

theorem ranks_separated {D:Set (X×ℝ)} {x:X} {v:Fin k→ℝ} (ex:exactRow D x v)
 {δ:ℝ} (sep:separated D δ x v):∀a b,(x,a)∈D→(x,b)∈D→a<b→δ≤b-a:=by
 intro a b ha hb lt
 obtain ⟨i,ei⟩:=(ex.2.symm ▸ (show a∈fieldSlice D x from ha) : a∈range v)
 obtain ⟨j,ej⟩:=(ex.2.symm ▸ (show b∈fieldSlice D x from hb) : b∈range v)
 rw [←ei,←ej] at lt ⊢
 linarith [sep.2 i j (ex.1.lt_iff_lt.mp lt)]

theorem useful_gap {D:Set (X×ℝ)} (dc:IsClosed D) {B:Set (Fin k→ℝ)} (compactB:IsCompact B)
 {U:Set X} (uo:IsOpen U) (un:U.Nonempty) [BaireSpace X] {f:X→Fin k→ℝ}
 (exactness:∀x∈U,exactRow D x (f x)) (bounds:∀x∈U,f x∈B):
 ¬U⊆gapBad D:=by
 classical
 let C (n:ℕ):Set X:={x|∃w∈B,separated D (Many14.tubeRadius n) x w}
 have closed (n:ℕ):IsClosed (C n):=closed_selection (sep_closed dc _) compactB
 have cover (x:X) (hx:x∈U):∃n,x∈C n:=by
   obtain ⟨n,hn⟩:=row_gap (row_of_exact (exactness x hx));exact ⟨n,f x,bounds x hx,hn⟩
 have reg (n:ℕ):∀ᶠ x in residual X,x∈C n→x∈interior (C n):=by
   have h:Dense (interior (C n) ∪ (C n)ᶜ):=by
     rw [dense_iff_closure_eq,closure_union,closure_compl]
     exact eq_univ_of_forall fun x=>by by_cases h:x∈interior (C n);exact Or.inl (subset_closure h);exact Or.inr h
   filter_upwards [residual_of_dense_open (isOpen_interior.union (closed n).isOpen_compl) h] with x hx' h'
   exact hx'.resolve_right (fun a=>a h')
 obtain ⟨x,hx,all⟩:=(dense_of_mem_residual (eventually_countable_forall.mpr reg)).inter_open_nonempty U uo un
 obtain ⟨n,hn⟩:=cover x hx
 let V:=U∩interior (C n)
 have xv:x∈V:=⟨hx,all n hn⟩
 have ev:Disjoint V (gapBad D):=by
   apply bad_of_separation (uo.inter isOpen_interior) (Many14.radius_pos n)
   intro y hy;obtain ⟨w,_,hw⟩:=interior_subset hy.2
   have e:=only_row (exactness y hy.1) (row_of_separated (Many14.radius_pos n) hw)
   exact ranks_separated (exactness y hy.1) (e ▸ hw)
 intro sub;exact Set.disjoint_left.mp ev xv (sub hx)

theorem local_separation {D:Set (X×ℝ)} {x:X} (off:x∉gapBad D):
 ∃V:Set X,IsOpen V ∧ x∈V ∧ ∃δ:ℝ,0<δ ∧ ∀y∈V,∀a b,(y,a)∈D→(y,b)∈D→a<b→δ≤b-a:=by
 have h:(x,(0:ℝ))∈(closure (gapSet D))ᶜ:=off
 obtain ⟨V,J,vo,jo,vx,jz,inc⟩:=isOpen_prod_iff.mp isClosed_closure.isOpen_compl x 0 h
 obtain ⟨r,pr,jr⟩:=Metric.mem_nhds_iff.mp (jo.mem_nhds jz)
 refine ⟨V,vo,vx,r,pr,?_⟩
 intro y hy a b ha hb lt
 by_contra! br
 have jm:b-a∈J:=jr (by simpa [Real.dist_eq,abs_of_pos (sub_pos.mpr lt)] using br)
 exact inc (show (y,b-a)∈V×ˢJ from ⟨hy,jm⟩) (subset_closure ⟨a,b,ha,hb,lt,rfl⟩)

end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel.Rows
end
