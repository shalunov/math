module
public import CharbonnelEscape14
public import CharbonnelVerticalContract14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel.Rows
variable {X:Type} [TopologicalSpace X] {k:ℕ}
def gap (L:Finset (Fin k)) (v:Fin k→ℝ) (t:ℝ):Prop:=∀i,(i∈L→v i<t) ∧ (i∉L→t<v i)
def band (U:Set X) (f:X→Fin k→ℝ) (L:Finset (Fin k)):Set (X×ℝ):={p|p.1∈U ∧ gap L (f p.1) p.2}

theorem gapCover (v:Fin k→ℝ) (t:ℝ):(∃i,v i=t) ∨ ∃L,gap L v t:=by
 classical
 by_cases hit:∃i,v i=t;exact Or.inl hit
 refine Or.inr ⟨Finset.univ.filter (fun i=>v i<t),fun i=>⟨fun h=>(Finset.mem_filter.mp h).2,?_⟩⟩
 intro no;exact lt_of_le_of_ne (le_of_not_gt (fun h=>no (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)))
     (fun e=>hit ⟨i,e.symm⟩)
theorem gap_avoids {v:Fin k→ℝ} {L} {t} (h:gap L v t) (i:Fin k):v i≠t:=by
 by_cases p:i∈L;exact ((h i).1 p).ne;exact ((h i).2 p).ne'

theorem band_open {U:Set X} (op:IsOpen U) {f:X→Fin k→ℝ} (cf:ContinuousOn f U) (L:Finset (Fin k)):
 IsOpen (band U f L):=by
 rw [isOpen_iff_mem_nhds];rintro ⟨x,t⟩ ⟨hx,hg⟩
 have near (i:Fin k):ContinuousAt (fun p:X×ℝ=>f p.1 i) (x,t):=
    (continuous_apply i).continuousAt.comp ((cf x hx).continuousAt (op.mem_nhds hx)|>.comp continuous_fst.continuousAt)
 have ev (i:Fin k):∀ᶠ p:X×ℝ in 𝓝 (x,t),(i∈L→f p.1 i<p.2) ∧ (i∉L→p.2<f p.1 i):=by
   by_cases l:i∈L
   · simpa [l] using ((near i).eventually_lt continuous_snd.continuousAt ((hg i).1 l))
   simpa [l] using (continuous_snd.continuousAt.eventually_lt (near i) ((hg i).2 l))
 filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (op.mem_nhds hx),eventually_all.mpr ev] with p hp ok
 exact ⟨hp,ok⟩

theorem sect_connect {U:Set X} (con:IsPreconnected U) (V:X→Set ℝ) {g:X→ℝ} (cg:ContinuousOn g U)
 (mem:∀x∈U,g x∈V x) (reach:∀x∈U,IsPreconnected (V x)):
 IsPreconnected {p:X×ℝ|p.1∈U ∧ p.2∈V p.1}:=by
 let G:=(fun x=>(x,g x)) '' U
 have gc:IsPreconnected G:=con.image _ (continuousOn_id.prodMk cg)
 let L (x:X):=Prod.mk x '' V x
 have lc x (hx:x∈U):IsPreconnected (L x):=(reach x hx).image _ (continuous_const.prodMk continuous_id).continuousOn
 have lg x (hx:x∈U):(G∩L x).Nonempty:=⟨(x,g x),⟨x,hx,rfl⟩,⟨_,mem x hx,rfl⟩⟩
 have gs:G⊆{p:X×ℝ|p.1∈U ∧ p.2∈V p.1}:=by rintro _ ⟨x,hx,rfl⟩;exact ⟨hx,mem x hx⟩
 have ls x (hx:x∈U):L x⊆{p:X×ℝ|p.1∈U ∧ p.2∈V p.1}:=by rintro _ ⟨r,hr,rfl⟩;exact ⟨hx,hr⟩
 apply isPreconnected_of_forall_pair;rintro ⟨x,t⟩ ⟨hx,ht⟩ ⟨y,s⟩ ⟨hy,hs⟩
 refine ⟨(G∪L x)∪L y,union_subset (union_subset gs (ls x hx)) (ls y hy),
  Or.inl (Or.inr ⟨t,ht,rfl⟩),Or.inr ⟨s,hs,rfl⟩,?_⟩
 exact (gc.union' (lg x hx) (lc x hx)).union' ((lg y hy).mono (inter_subset_inter_left _ subset_union_left)) (lc y hy)

theorem center {U:Set X} {f:X→Fin k→ℝ} (cont:ContinuousOn f U) (order:∀x∈U,StrictMono (f x))
 (L:Finset (Fin k)) (hit:(band U f L).Nonempty) : ∃g:X→ℝ,ContinuousOn g U ∧ ∀x∈U,gap L (f x) (g x):=by
 classical
 obtain ⟨⟨x₀,t⟩,hx,hg⟩:=hit
 have ci (i:Fin k):ContinuousOn (fun x=>f x i) U:=(continuous_apply i).continuousOn.comp cont (mapsTo_univ ..)
 have inter (a b:Fin k) (ha:a∈L) (hb:b∉L):a<b:=(order _ hx).lt_iff_lt.mp (((hg a).1 ha).trans ((hg b).2 hb))
 by_cases lo:L.Nonempty
 · let a:=L.max' lo
   have la:a∈L:=L.max'_mem lo
   by_cases hi:Lᶜ.Nonempty
   · let b:=(Lᶜ).min' hi
     have ub:b∉L:=Finset.mem_compl.mp ((Lᶜ).min'_mem hi)
     refine ⟨fun x=>(f x a+f x b)/2,((ci a).add (ci b)).div_const 2,?_⟩
     intro x hx i
     have ab:=order x hx (inter a b la ub)
     constructor
     · intro l;have le: f x i≤f x a:=(order x hx).monotone (L.le_max' i l);linarith
     · intro h;have le:f x b≤f x i:=(order x hx).monotone ((Lᶜ).min'_le i (Finset.mem_compl.mpr h));linarith
   · refine ⟨fun x=>f x a+1,(ci a).add continuousOn_const,fun x hx i=>⟨?_,?_⟩⟩
     · intro l;have h: f x i≤f x a:=(order x hx).monotone (L.le_max' i l);linarith
     exact fun h=>False.elim (hi ⟨i,Finset.mem_compl.mpr h⟩)
 · by_cases hi:Lᶜ.Nonempty
   · let b:=(Lᶜ).min' hi
     refine ⟨fun x=>f x b-1,(ci b).sub continuousOn_const,fun x hx i=>⟨fun h=>False.elim (lo ⟨i,h⟩),?_⟩⟩
     intro h;have le:f x b≤f x i:=(order x hx).monotone ((Lᶜ).min'_le i (Finset.mem_compl.mpr h));linarith
   exact ⟨fun _=>0,continuousOn_const,fun _ _ i=>⟨fun h=>False.elim (lo ⟨i,h⟩),fun h=>False.elim (hi ⟨i,Finset.mem_compl.mpr h⟩)⟩⟩

theorem band_connected {U:Set X} (con:IsPreconnected U) {f:X→Fin k→ℝ} (cont:ContinuousOn f U)
 (order:∀x∈U,StrictMono (f x)) (L:Finset (Fin k)): IsPreconnected (band U f L):=by
 rcases (band U f L).eq_empty_or_nonempty with empty|hit
 · rw [empty];exact isPreconnected_empty
 obtain ⟨g,cg,inside⟩:=center cont order L hit
 apply sect_connect con (fun x=>{t|gap L (f x) t}) cg inside
 intro x _;apply Set.OrdConnected.isPreconnected;constructor
 intro a ha b hb t ht i
 exact ⟨fun h=>((ha i).1 h).trans_le ht.1,fun h=>ht.2.trans_lt ((hb i).2 h)⟩
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel.Rows
end
