module
public import CharbonnelSheets14
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel.Rows
variable {X:Type} [TopologicalSpace X] {K k:ℕ}
def escapeSet (D:Set (X×ℝ)):Set (X×ℝ):={p|0<p.2 ∧ ∃a,(p.1,a)∈D ∧ 1 < |a| * p.2}
def escapeBad (D:Set (X×ℝ)):Set X:={x|(x,(0:ℝ))∈closure (escapeSet D)}
def boundedBox (k:ℕ) (r:ℝ):Set (Fin k→ℝ):=Set.pi univ (fun _=>Icc (-r) r)
theorem cpBox (k:ℕ) (r:ℝ):IsCompact (boundedBox k r):=isCompact_univ_pi fun _=>isCompact_Icc

theorem regular_patch [BaireSpace X] {U:Set X} (uo:IsOpen U) (un:U.Nonempty) (C:ℕ→Set X)
 (cl:∀n,IsClosed (C n)) (cover:∀x∈U,∃n,x∈C n):∃V:Set X,IsOpen V ∧ V.Nonempty ∧ V⊆U ∧ ∃n,V⊆C n:=by
 have reg (n:ℕ):∀ᶠ x in residual X,x∈C n→x∈interior (C n):=by
   have dense:Dense (interior (C n) ∪ (C n)ᶜ):=by
     rw [dense_iff_closure_eq,closure_union,closure_compl]
     exact eq_univ_of_forall fun x=>by by_cases h:x∈interior (C n);exact Or.inl (subset_closure h);exact Or.inr h
   filter_upwards [residual_of_dense_open (isOpen_interior.union (cl n).isOpen_compl) dense] with x hx h
   exact hx.resolve_right (fun a=>a h)
 obtain ⟨x,hx,all⟩:=(dense_of_mem_residual (eventually_countable_forall.mpr reg)).inter_open_nonempty U uo un
 obtain ⟨n,hn⟩:=cover x hx
 exact ⟨U∩interior (C n),uo.inter isOpen_interior,⟨x,hx,all n hn⟩,inter_subset_left,n,inter_subset_right.trans interior_subset⟩

theorem bounded_patch [BaireSpace X] {D:Set (X×ℝ)} (dc:IsClosed D)
 {U:Set X} (uo:IsOpen U) (un:U.Nonempty) {f:X→Fin k→ℝ} (exactness:∀x∈U,exactRow D x (f x)):
 ∃V:Set X,IsOpen V ∧ V.Nonempty ∧ V⊆U ∧ ∃m:ℕ,∀x∈V,f x∈boundedBox k m:=by
 classical
 let C (n:ℕ):Set X:={x|∃w∈boundedBox k n,separated D (Many14.tubeRadius n) x w}
 have cl (n:ℕ):IsClosed (C n):=closed_selection (sep_closed dc _) (cpBox ..)
 have cover (x:X) (hx:x∈U):∃n,x∈C n:=by
   obtain ⟨n,s⟩:=row_gap (row_of_exact (exactness x hx))
   obtain ⟨m,hm⟩:=exists_nat_ge ‖f x‖
   let N:=max n m
   have le:(m:ℝ)≤N:=by exact_mod_cast le_max_right n m
   have rad:Many14.tubeRadius N≤Many14.tubeRadius n:=one_div_le_one_div_of_le (by positivity)
           (by change (n:ℝ)+1≤(N:ℝ)+1;exact_mod_cast Nat.add_le_add_right (le_max_left n m) 1)
   refine ⟨N,f x,fun i _=>abs_le.mp (((norm_le_pi_norm (f x) i).trans hm).trans le),s.1,fun i j lt=>?_⟩
   linarith [s.2 i j lt]
 obtain ⟨V,vo,vn,inc,n,c⟩:=regular_patch uo un C cl cover
 refine ⟨V,vo,vn,inc,n,fun x hx=>?_⟩
 obtain ⟨w,bnd,sep⟩:=c hx
 rwa [only_row (exactness x (inc hx)) (row_of_separated (Many14.radius_pos n) sep)] at bnd

theorem bounded_no_escape {D:Set (X×ℝ)} {V:Set X} (op:IsOpen V) (m:ℕ)
 (bound:∀x∈V,∀t,(x,t)∈D→|t|≤m):Disjoint V (escapeBad D):=by
 apply Set.disjoint_left.mpr;intro x hx bad
 let r:=Many14.tubeRadius m
 have pr:0<r:=Many14.radius_pos m
 obtain ⟨⟨y,z⟩,⟨hy,hz⟩,pos,t,ht,high⟩:=_root_.mem_closure_iff.mp bad (V×ˢIio r) (op.prod isOpen_Iio) ⟨hx,pr⟩
 have h:=mul_le_mul_of_nonneg_right (bound y hy t ht) pos.le
 have sz:(m:ℝ)*z<1:=by
    have hz':z<1/((m:ℝ)+1):=hz
    have prod: z*((m:ℝ)+1)<1:=(lt_div_iff₀ (by positivity)).mp hz'
    nlinarith
 exact sz.not_ge (high.trans_le h).le

theorem bounded_near {D:Set (X×ℝ)} {x:X} (off:x∉escapeBad D):
 ∃V:Set X,IsOpen V ∧ x∈V ∧ ∃R:ℝ,∀y∈V,∀t,(y,t)∈D→|t|≤R:=by
 obtain ⟨V,J,vo,jo,xv,jz,inc⟩:=isOpen_prod_iff.mp (isClosed_closure (s:=escapeSet D)).isOpen_compl x 0 off
 obtain ⟨r,pr,jr⟩:=Metric.mem_nhds_iff.mp (jo.mem_nhds jz)
 have ph:0<r/2:=by positivity
 have tJ:r/2∈J:=jr (by simpa [Real.dist_eq,abs_of_pos ph,abs_of_pos pr] using half_lt_self pr)
 refine ⟨V,vo,xv,1/(r/2),fun y hy t ht=>?_⟩
 by_contra! bad
 exact inc (show (y,r/2)∈V×ˢJ from ⟨hy,tJ⟩) (subset_closure ⟨ph,t,ht,(div_lt_iff₀ ph).mp bad⟩)

/-- Escape to infinity is handled by exactly one additional positive test.
No bound whatsoever is imposed on a vertical fibre of the original set. -/
theorem unbounded_sheets [BaireSpace X] {D:Set (X×ℝ)} (dc:IsClosed D) (thin:interior D=∅)
 (caps:∀x,PieceCover K (fieldSlice D x)) {U:Set X} (op:IsOpen U) (un:U.Nonempty)
 (tests:∀j,j≤K+1→agrees U (atLeast D j)) (gaps:agrees U (gapBad D)) (esc:agrees U (escapeBad D)):
 ∃k≤K,∃f:X→Fin k→ℝ,ContinuousOn f U ∧ (∀x∈U,exactRow D x (f x)) ∧
 ∀x∈U,∀i t,f x i=t ↔ ∃v:Fin k→ℝ,row D x v ∧ v i=t:=by
 classical
 obtain ⟨k,lim,f,hf⟩:=choose_rows dc thin caps op un tests
 obtain ⟨V,vo,vn,vU,m,bnd⟩:=bounded_patch dc op un hf
 have good:=gaps.resolve_left (fun sub=>useful_gap dc (cpBox k m) vo vn (fun x hx=>hf x (vU hx)) bnd (vU.trans sub))
 have non:Disjoint V (escapeBad D):=by
   apply bounded_no_escape vo m;intro x hx t ht
   obtain ⟨i,rfl⟩:=((hf x (vU hx)).2.symm ▸ (show t∈fieldSlice D x from ht):t∈range (f x))
   exact abs_le.mpr (bnd x hx i (mem_univ _))
 have clean:=esc.resolve_left (fun sub=>by obtain ⟨x,hx⟩:=vn;exact Set.disjoint_left.mp non hx (sub (vU hx)))
 refine ⟨k,lim,f,?_,hf,?_⟩
 · intro x hx;obtain ⟨V,vo,xv,R,bR⟩:=bounded_near (D:=D) (fun h=>Set.disjoint_left.mp clean hx h)
   apply (continuousWithinAt_inter (vo.mem_nhds xv)).mp
   apply ranked_continuous dc (cpBox k R) (U:=U∩V) (f:=f) (fun _ h=>hf _ h.1) _ (good.mono_left inter_subset_left) x ⟨hx,xv⟩
   intro y hy i _;exact abs_le.mp (bR y hy.2 _ ((row_of_exact (hf y hy.1)).2 i))
 · intro x hx i t;constructor
   · exact fun e=>⟨f x,row_of_exact (hf x hx),e⟩
   rintro ⟨w,hw,e⟩;simpa [only_row (hf x hx) hw] using e
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel.Rows
end
