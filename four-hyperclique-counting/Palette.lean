module

public import SharpHyperclique

@[expose] public section
set_option backward.privateInPublic true



/- A finite palette of ground constants, fixed BEFORE n.  This is an independent
corollary: no changes to the exponent proof, no assertion about uniform time. -/
noncomputable section
open Finset Fintype HC
open scoped Classical
namespace HC4.Palette
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {A B C K R : Type} [CommRing R] [Field K] {G : Set R}
    [Fintype A] [Fintype B] [Fintype C] {r d : ℕ} {S : Finset K}
    {H W N b q U rank ℓ n : ℕ}
    {X Y : Type} [Fintype X] [Fintype Y]

def SmallRank (S : Finset K) (T : A → B → C → K) (r : ℕ) : Prop :=
  ∃ f : A → Fin r → K, ∃ g : B → Fin r → K, ∃ h : C → Fin r → K,
    (∀ a b c, T a b c = ∑ i, f a i * g b i * h c i) ∧
    (∀ i u, f i u ∈ S) ∧ (∀ i u, g i u ∈ S) ∧ (∀ i u, h i u ∈ S)

structure FastWith (S : Finset K) (T : WiredSource K q W b r) (U rank : ℕ) : Prop where
  rin : Fintype.card (Source q b U) ≤ rank
  rout : Fintype.card (Dest q b U r) ≤ rank
  zero : 0 ∈ S
  decomp : ∀ s : Fin U → Tag b W, SmallRank S (layer T s) rank

lemma palette {T : WiredSource K q W b r} (hf : Fast T U rank) :
    ∃ S : Finset K, FastWith S T U rank := by
  choose f g h he using hf.decomp
  let setOfCoeffs {I : Type} [Fintype I] (t : (Fin U → Tag b W) → I → Fin rank → K) :=
    univ.image (fun z : (Fin U → Tag b W) × I × Fin rank => t z.1 z.2.1 z.2.2)
  have all {I : Type} [Fintype I] (t : (Fin U → Tag b W) → I → Fin rank → K)
      (s : Fin U → Tag b W) (x : I) (i : Fin rank) : t s x i ∈ setOfCoeffs t :=
    Finset.mem_image.mpr ⟨(s,x,i),mem_univ _,rfl⟩
  refine ⟨insert 0 (setOfCoeffs f ∪ setOfCoeffs g ∪ setOfCoeffs h),hf.rin,hf.rout,
    mem_insert_self _ _,fun s => ⟨f s,g s,h s,he s,?_,?_,?_⟩⟩
  · exact fun x i => mem_insert_of_mem (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (all f s x i)))))
  · exact fun x i => mem_insert_of_mem (mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (all g s x i)))))
  · exact fun x i => mem_insert_of_mem (mem_union.mpr (Or.inr (all h s x i)))

theorem fixed_contract_runs (ha : Fintype.card A ≤ r) (hb : Fintype.card B ≤ r)
    (hc : Fintype.card C ≤ r) (hz0 : 0 ∈ S) (a : K →+* R) (haG : ∀ x ∈ S, a x ∈ G)
    (T : Fin d → A → B → C → K) (hr : ∀ i, SmallRank S (T i) r)
    (v : (Fin d → A) → R) (w : (Fin d → B) → R) (hv : ∀ x, v x ∈ G) (hw : ∀ y, w y ∈ G) :
    Runs G ((6*d*r+1)*r^d) (Set.range (contract (fun i x y z => a (T i x y z)) v w)) := by
  choose F J L hh hf hj hl using hr
  let F' (i : Fin d) (x : A) (u : Fin r) := a (F i x u)
  let J' (i : Fin d) (x : B) (u : Fin r) := a (J i x u)
  let L' (i : Fin d) (u : Fin r) (z : C) := a (L i z u)
  rw [contract_transform _ _ _ F' J' L' (by
    intro i x y z
    simp only [hh,map_sum,map_mul,F',J',L'])]
  have hz : (0:R) ∈ G := by simpa using haG 0 hz0
  have hs := (transform_runs ha (Fintype.card_fin r).le F' v hz
    (fun i x u => haG _ (hf i x u)) hv).both (transform_runs hb (Fintype.card_fin r).le J' w hz
      (fun i x u => haG _ (hj i x u)) hw)
  refine (hs.seq (m:=r^d + d*2*r*r^d) ?_).inc (le_of_eq (by ring))
  intro G' hG hvw
  have hw' : Runs G' (r^d) (Set.range (fun s => transform F' v s * transform J' w s)) := by
    simpa only [Fintype.card_fun,Fintype.card_fin,mul_one] using
      Runs.family' (fun s => transform F' v s * transform J' w s) (fun s => Runs.times
        (hvw (Or.inl ⟨s,rfl⟩)) (hvw (Or.inr ⟨s,rfl⟩)))
  refine hw'.seq (fun G'' hG' hm => transform_runs (Fintype.card_fin r).le hc L' _ (hG' <| hG hz)
    (fun i u z => hG' <| hG <| haG _ (hl i z u)) (fun s => hm ⟨s,rfl⟩))

lemma fixed_mix_runs {T : WiredSource K q W b r} (e : X ≃ XGrid ℓ U q b)
    (s : Grid ℓ U (Tag b W)) (hf : FastWith S T U rank) (a : K →+* R) (haG : ∀ x ∈ S, a x ∈ G)
    (A B : X → X → X → R) (hA : ∀ x i j, A x i j ∈ G) (hB : ∀ x i j, B x i j ∈ G) :
    Runs G ((6*ℓ*rank+1)*rank^ℓ)
      (Set.range (mix A B (fun x y t => a (factors e T s x y t)))) := by
  refine (fixed_contract_runs hf.rin hf.rin hf.rout hf.zero a haG (fun i => layer T (s i))
    (fun i => hf.decomp _) (packin e A) (packin e B)
    (fun x => hA _ _ _) (fun x => hB _ _ _)).into ?_
  rintro _ ⟨z,rfl⟩
  exact ⟨pack e (Equiv.refl _) z,contract_eq_mix e T s a A B z⟩

lemma fixed_square_runs {T : WiredSource K q W b r} (e : X ≃ XGrid ℓ U q b)
    (s t : Grid ℓ U (Tag b W)) (hf : FastWith S T U rank) (a : K →+* R) (haG : ∀ x ∈ S, a x ∈ G)
    (A B C D : Table X R) (hA : ∀ x i j, A x i j ∈ G) (hB : ∀ x i j, B x i j ∈ G)
    (hC : ∀ x i j, C x i j ∈ G) (hD : ∀ x i j, D x i j ∈ G) :
    Runs G ((12*ℓ*rank+4)*rank^ℓ) {square A B C D (wick
      (fun x y z => a (factors e T s x y z)) (fun x y z => a (factors e T t x y z)))} := by
  rw [square_dot]
  have h := (fixed_mix_runs e s hf a haG A B hA hB).both (fixed_mix_runs e t hf a haG C D hC hD)
  refine (h.seq (m:=rank^ℓ*2) ?_).inc (le_of_eq (by ring))
  intro H hG hm
  have hz : (0:R) ∈ H := by simpa using hG (haG 0 hf.zero)
  refine (Runs.sumAll (n:=1) _ hz (fun z => Runs.times
    (hm (Or.inl ⟨z,rfl⟩)) (hm (Or.inr ⟨twist z,rfl⟩)))).inc ?_
  apply Nat.mul_le_mul_right
  rw [Fintype.card_congr (pack e (Equiv.refl (YGrid ℓ U r))),Fintype.card_fun,Fintype.card_fin]
  exact Nat.pow_le_pow_left hf.rout _

lemma fixed_dword_runs {f : Cross K q H W} {T : WiredSource K q W b r} (ht : Splits f T)
    (hf : FastWith S T U rank) (hb : 4*H+2 ≤ b) (a : K →+* R) (haG : ∀ x ∈ S, a x ∈ G)
    (p₀ : Slab ℓ U b d) (s : Fin d → Channel W) (A B C D : Table (Words q d) R)
    (hA : ∀ x i j, A x i j ∈ G) (hB : ∀ x i j, B x i j ∈ G)
    (hC : ∀ x i j, C x i j ∈ G) (hD : ∀ x i j, D x i j ∈ G) :
    Runs G ((12*ℓ*rank+4)*rank^ℓ) {square A B C D (dword f a s)} := by
  obtain ⟨p,hp⟩ := balanced p₀ s f.small hb
  have hi := dword_grid ht a p s hp
  cases h : direct s
  · have he : turnW (dword f a s) = wick (sidevec p s true T a) (sidevec p s false T a) := by
      funext x y z v
      simpa only [turnW,h,Bool.false_eq_true,if_false] using hi x v z y
    rw [square_swap,he]
    exact fixed_square_runs (gridEq q p) (tile p s true) (tile p s false) hf a haG _ _ _ _
      (fun x i j => hA x j i) (fun x i j => hD x j i) (fun x i j => hC x j i) (fun x i j => hB x j i)
  · have he : dword f a s = wick (sidevec p s true T a) (sidevec p s false T a) := by
      funext x y z v
      simpa only [h,if_true] using hi x y z v
    rw [he]
    exact fixed_square_runs (gridEq q p) (tile p s true) (tile p s false) hf a haG _ _ _ _ hA hB hC hD
theorem fixed_quad_runs (E : Engine K N H W b r U rank) (hf : FastWith S E.T U rank) (a : K →+* R) (haG : ∀ x ∈ S, a x ∈ G)
    (h : d = span U b ℓ) (A B C D : Table (Words (side N) d) R)
    (hA : ∀ x i j, A x i j ∈ G) (hB : ∀ x i j, B x i j ∈ G)
    (hC : ∀ x i j, C x i j ∈ G) (hD : ∀ x i j, D x i j ∈ G) :
    Runs G (price W U b rank ℓ) {quad A B C D} := by
  subst d
  rw [← square_quad,dword_sum E.f a,square_sum A B C D (dword E.f a)]
  have hz : (0:R) ∈ G := by simpa using haG 0 hf.zero
  simpa only [Fintype.card_fun,chan_card,Fintype.card_fin,price,channels] using
    Runs.sumAll _ hz (fun s => fixed_dword_runs E.valid hf E.hb a haG (slab ℓ U b) s A B C D hA hB hC hD)

theorem fixed_tetra_runs (E : Engine K N H W b r U rank) (hf : FastWith S E.T U rank) (a : K →+* R) (haG : ∀ x ∈ S, a x ∈ G)
    (hd : 2*N^2+3 ≤ span U b ℓ) (hn : n ≤ seed N ^ span U b ℓ)
    (A B C D : Table (Fin n) R)
    (hA : ∀ x i j, A x i j ∈ G) (hB : ∀ x i j, B x i j ∈ G)
    (hC : ∀ x i j, C x i j ∈ G) (hD : ∀ x i j, D x i j ∈ G) :
    Runs G (price W U b rank ℓ) {tetra A B C D} := by
  obtain ⟨t⟩ := label_exists N n _ hd hn
  obtain ⟨e⟩ := pairable N (span U b ℓ)
  have hz : (0:R) ∈ G := by simpa using haG 0 hf.zero
  rw [tetra_quad t e]
  exact fixed_quad_runs E hf a haG rfl _ _ _ _
    (extension_mem _ (t.α_inj e) _ hA hz) (extension_mem _ (t.β_inj e) _ hB hz)
    (extension_mem _ (t.γ_inj e) _ hC hz) (extension_mem _ (t.δ_inj e) _ hD hz)

abbrev Cap (S : Finset K) (n : ℕ) := ↥S ⊕ Input n

def val (S : Finset K) (n : ℕ) : Cap S n → MvPolynomial (Input n) K :=
  Sum.elim (fun k => MvPolynomial.C k.val) (vars K n)

theorem fixed_symbolic (E : Engine K N H W b r U rank) (hf : FastWith S E.T U rank)
    (hd : 2*N^2+3 ≤ span U b ℓ) (hn : n ≤ seed N ^ span U b ℓ) :
    ∃ p : Circuit (Cap S n), p.gates ≤ price W U b rank ℓ ∧
      p.eval (val S n) = result (vars K n) := by
  let x := vars K n
  let G := Set.range (val S n)
  have h (i : Fin 4) (a b c : Fin n) : tab x i a b c ∈ G := ⟨Sum.inr (i,a,b,c),rfl⟩
  have ha (k : K) (hk : k ∈ S) : MvPolynomial.C k ∈ G := ⟨Sum.inl ⟨k,hk⟩,rfl⟩
  have hr := fixed_tetra_runs E hf MvPolynomial.C ha hd hn _ _ _ _ (h 0) (h 1) (h 2) (h 3)
  exact Circuit.realize hr (val S n) (by rfl) _ rfl

theorem fixed_specialize {p : Circuit (Cap S n)} (hp : p.eval (val S n) = result (vars K n))
    (a : K →+* R) (v : Input n → R) : p.eval (Sum.elim (fun k => a k.val) v) = result v := by
  let m := MvPolynomial.eval₂Hom a v
  have he := congrArg m hp
  rw [Circuit.natural, result_map] at he
  have hx : (⇑m ∘ vars K n) = v := by
    funext i
    simp [m,vars]
  have hy : (⇑m ∘ val S n) = Sum.elim (fun k => a k.val) v := by
    funext i
    cases i <;> simp [m,val,vars]
  rw [hx, hy] at he
  exact he

theorem finite_constants (K : Type) [Field K] :
    ∃ S : Finset K, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      ∃ p : Circuit (↥S ⊕ Fin 4 × Fin n × Fin n × Fin n),
        (p.gates:ℝ) ≤ C * (n:ℝ)^(3.731:ℝ) ∧
        ∀ (R : Type) [CommRing R] (a : K →+* R) (v : Fin 4 × Fin n × Fin n × Fin n → R),
          p.eval (Sum.elim (fun k => a k.val) v) =
          ∑ i, ∑ j, ∑ k, ∑ l, (v (0,i,j,k) * v (1,i,j,l)) * (v (2,i,k,l) * v (3,j,k,l)) := by
  obtain ⟨N,H,W,b,r,U,rank,⟨E⟩⟩ := engine_exists K
  obtain ⟨S,hS⟩ := palette E.fast
  obtain ⟨C,hC,hb⟩ := pack_power E
  refine ⟨S,C,hC,fun n hn => ?_⟩
  obtain ⟨ℓ,hd,hcap,hp⟩ := hb n hn
  obtain ⟨p,hs,he⟩ := fixed_symbolic E hS hd hcap
  exact ⟨p,(Nat.cast_le.mpr hs).trans hp, fun R _ a v => (fixed_specialize he a v).trans (result_eq v)⟩

end HC4.Palette
end
