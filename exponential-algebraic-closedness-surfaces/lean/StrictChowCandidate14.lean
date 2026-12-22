module
public import StrictBankPolynomials14
public import StrictVectorRational14
public import StrictLinearIncidence14
@[expose] public section
noncomputable section
open Set Algebra MvPolynomial PrimeSpectrum Topology
open scoped Classical
namespace EAC.ResultI.Return14
variable {R S σ : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S] [Fintype σ] {D : ℕ}

def candidate (g:R→ₐ[ℂ]S) (x:BoxSlot σ D→S) (k:ℕ) (i:BoxSlot σ D) (τ:R→ₐ[ℂ]ℂ) (c:BoxSlot σ D→ℂ) :=
  annAt g x τ c ∧ c i=1 ∧ allowed k c

theorem candidate_test [IsNoetherianRing R] [Algebra.FiniteType ℂ S] (g:R→ₐ[ℂ]S) (x:BoxSlot σ D→S)
    (k:ℕ) (i:BoxSlot σ D) : TupleTest R (BoxSlot σ D) (candidate g x k i) := by
  let J:=BoxSlot σ D
  let A:=MvPolynomial J R
  have pivot : PlaceConstructible A (fun ω=>slot ω i=1) :=
    (equal_test (X i : A) 1).congr (fun ω=>by simp [slot])
  have mask : PlaceConstructible A (fun ω=>allowed k (slot ω)) := by
    change PlaceConstructible A (fun ω=>∀j:J,k<weight j.val → slot ω j=0)
    apply all_test (R:=A) (J:=J) (fun (j:J) ω=>k<weight j.val → slot ω j=0)
    intro j
    by_cases hi:k<weight j.val
    · exact (equal_test (X j : A) 0).congr (fun ω=>by simp [hi,slot])
    · exact ⟨univ,.univ,fun ω=>by simp [hi]⟩
  exact (ann_constructible g x).and (pivot.and mask)

def boundedGenerator (g:R→ₐ[ℂ]S) (x:BoxSlot σ D→S) (τ:R→ₐ[ℂ]ℂ) (F:MvPolynomial σ ℂ) :=
  F≠0 ∧ F.totalDegree≤D ∧ ∀c:BoxSlot σ D→ℂ, annAt g x τ c ↔ F∣pack c

theorem degree_pivot (g:R→ₐ[ℂ]S) (x:BoxSlot σ D→S) (τ:R→ₐ[ℂ]ℂ)
    (F:MvPolynomial σ ℂ) (h:boundedGenerator g x τ F) :
    ∃k : Fin (D+1),∃i:BoxSlot σ D,∃!c,candidate g x k.val i τ c := by
  obtain ⟨nf,bd,gen⟩:=h
  obtain ⟨s,hs⟩:=Finset.nonempty_iff_ne_empty.mpr (by simpa using nf : F.support≠∅)
  let i:BoxSlot σ D:=⟨s,support_box F D bd hs⟩
  obtain ⟨c,hc,uniq⟩:=normalized_unique nf bd i (mem_support_iff.mp hs)
  exact ⟨⟨F.totalDegree,Nat.lt_succ_of_le bd⟩,i,c,⟨(gen c).mpr hc.1,hc.2⟩,
    fun v vgood=>uniq v ⟨(gen v).mp vgood.1,vgood.2⟩⟩

theorem dense_tag [IsDomain R] {J : Type} [Fintype J] (P:J→(R→ₐ[ℂ]ℂ)→Prop)
    (dense:∀h:R,h≠0 → ∃τ:R→ₐ[ℂ]ℂ,τ h≠0 ∧ ∃j,P j τ) :
    ∃j,∀h:R,h≠0 → ∃τ:R→ₐ[ℂ]ℂ,τ h≠0 ∧ P j τ := by
  by_contra! no
  choose a live bad using no
  obtain ⟨τ,nτ,j,hj⟩:=dense (∏i,a i) (Finset.prod_ne_zero_iff.mpr fun i _=>live i)
  rw [map_prod] at nτ
  exact bad j τ (Finset.prod_ne_zero_iff.mp nτ j (Finset.mem_univ j)) hj

/-- For normalized minimal-degree coefficients, some single degree, coefficient pivot and
rational vector work over a single principal open, not a point-dependent selection. -/
theorem rational_candidate [IsDomain R] [Algebra.FiniteType ℂ R] [Algebra.FiniteType ℂ S] [IsNoetherianRing R]
    (g:R→ₐ[ℂ]S) (x:BoxSlot σ D→S)
    (dense:∀h:R,h≠0 → ∃τ:R→ₐ[ℂ]ℂ,τ h≠0 ∧ ∃F,boundedGenerator g x τ F) :
    ∃k : Fin (D+1),∃i : BoxSlot σ D,∃a b : BoxSlot σ D→R,∃h:R,h≠0 ∧
    ∀τ:R→ₐ[ℂ]ℂ,τ h≠0 → (∀j,τ (b j)≠0) ∧
      let c:=fun j=>τ (a j)/τ (b j)
      candidate g x k.val i τ c ∧ ∀v,candidate g x k.val i τ v → v=c := by
  let J:=BoxSlot σ D
  let P (tag:Fin (D+1)×J) (τ:R→ₐ[ℂ]ℂ) := ∃!c,candidate g x tag.1.val tag.2 τ c
  have dt (h:R) (nh:h≠0) : ∃τ:R→ₐ[ℂ]ℂ,τ h≠0 ∧ ∃tag,P tag τ := by
    obtain ⟨τ,live,F,hF⟩:=dense h nh
    obtain ⟨k,i,uniq⟩:=degree_pivot g x τ F hF
    exact ⟨τ,live,(k,i),uniq⟩
  obtain ⟨⟨k,i⟩,tag⟩:=dense_tag P dt
  letI : Nonempty J:=⟨i⟩
  let G:=candidate g x k.val i
  let Q (τ:R→ₐ[ℂ]ℂ) (c:J→ℂ) := G τ c ∧ ∀d,G τ d→d=c
  have geo : TupleTest R J Q := (candidate_test g x k.val i).unique_part
  obtain ⟨a,b,h,nh,formula⟩:=vector_on_open Q geo (fun _ c d hc hd=>(hc.2 d hd.1).symm) tag
  exact ⟨k,i,a,b,h,nh,formula⟩
end EAC.ResultI.Return14
end
