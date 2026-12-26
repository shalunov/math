import IU641Node
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}

open TailLift
namespace Trio
variable {F X Y : M.obj} {p q k l a b i j r d n : N M} {x y z : M.obj}


theorem finite_cont (h : Reduction1 M F) (hx : M.mem x (grid M)) (p l d : N M) :
    ∃ a, ∀ y, M.mem y (grid M) → Square M x y a → Same (out F p x) (out F p y) l d := by
  let t (i b : N M) := ∀ y, M.mem y (grid M) → Square M (front p x i) y b →
    Square M (read M F (front p x i)) (read M F y) (plus l d)
  obtain ⟨a,u⟩ := boundN (p:=t) (by
    intro Δ C i b hi hb
    unfold t Square digit
    repeat' first | with_reducible apply frontV | fo2)
    (threeN M) (fun i _ => h.2.1 _ (front_mem p hx i) _)
  refine ⟨a,?_⟩
  intro y hy s i hi r hr j hj
  obtain ⟨b,e,g⟩ := u _ hi
  rw [out_eq,out_eq]
  exact g _ (front_mem p hy i) (splice_sq _ (sq_le s e)) r j (tll hr (leP _ _)) (tll hj (leQ _ _))

/-- Shrink a common tail neighborhood. In each of the first l output
rows, either all three rows agree throughout the neighborhood, or a
finite depth already distinguishes two of them everywhere. -/
theorem settle (h : Reduction1 M F) (hx : M.mem x (grid M)) (p a d l : N M) :
    ∃ y b t, M.mem y (grid M) ∧ Square M x y a ∧ a ≤ b ∧ d < t ∧
      ∀ z, M.mem z (grid M) → Square M y z b → Settled (out F p z) l t := by
  apply D.ind (r:=fun l => ∃ y b t, M.mem y (grid M) ∧ Square M x y a ∧ a ≤ b ∧ d < t ∧
    ∀ z, M.mem z (grid M) → Square M y z b → Settled (out F p z) l t) _ _ _ l
  · unfold Square digit
    repeat' first | with_reducible apply settledD | with_reducible apply outV | fo2
  · exact ⟨x,a,S d,hx,sq_self _ _ _,refl _,next _,fun _ _ _ r hr => (lt0 _ hr).elim⟩
  rintro i ⟨y,b,t,hy,e,u,v,s⟩
  by_cases q : ∃ z j, M.mem z (grid M) ∧ Square M y z b ∧ Diff (out F p z) i j
  · obtain ⟨z,j,hz,g,f⟩ := q
    obtain ⟨c,w⟩ := finite_cont h hz p (S i) (S j)
    refine ⟨z,plus b c,plus t (S j),hz,sq_chain e (sq_le g u),ll u (leP _ _),
      tll v (leP _ _),?_⟩
    intro z' hz' b' r hr flat
    rcases ltS.mp hr with rfl|k
    · exact (flat j (tll (next _) (leQ _ _)) ((w z' hz' (sq_le b' (leQ _ _))).diff
        (next _) (next _) f)).elim
    · exact s _ hz' (sq_chain g (sq_le b' (leP _ _))) r k
        (fun j hj => flat j (tll hj (leP _ _)))
  · refine ⟨y,b,t,hy,e,u,v,?_⟩
    intro z hz w r hr flat
    rcases ltS.mp hr with rfl|k
    · exact fun j f => q ⟨z,j,hz,w,f⟩
    · exact s z hz w r k flat

/-- Recode the common tail neighborhood by one natural number, keeping
the three heads, both cuts, and all previously imposed open conditions. -/
theorem tighten (h : Reduction1 M F) (hx : M.mem x (grid M)) (p a d : N M)
    (tail : ∀ z, M.mem z (grid M) → Square M x z a → ∀ i, i < threeN M →
      TailFrom M (L p) (arr M (out F p z) i) (read M F z)) :
    ∃ q, K q = K p ∧ L q = L p ∧ d < depth q ∧ Sound F q ∧
      Square M x (hub q) a ∧ (∀ i, front q (hub q) i = front p (hub q) i) ∧
      sample F q = out F p (hub q) := by
  obtain ⟨y,b,t,hy,e,u,v,s⟩ := settle h hx p a d (L p)
  obtain ⟨c,w⟩ := finite_cont h hy p (L p) t
  obtain ⟨j,g⟩ := approx M y (plus b c)
  let q := index (K p) (L p) t (plus b c) j (hi (hi (hi (hi (hi p)))))
  have eqK : K q = K p := lo_cp _ _
  have eqL : L q = L p := by simp only [q,L,index,hi_cp,lo_cp]
  have eqD : depth q = t := by simp only [q,depth,index,hi_cp,lo_cp]
  have eqA : rad q = plus b c := by simp only [q,rad,index,hi_cp,lo_cp]
  have eqH : hub q = point j := by simp only [q,hub,index,hi_cp,lo_cp]
  have eqF (z : M.obj) (i : N M) : front q z i = front p z i := by
    rw [front,eqK,front]
    simp only [q,mask,index,hi_cp]
  have eqO (z : M.obj) : out F q z = out F p z := by
    unfold out
    rw [show (fun i => read M F (front q z i)) = (fun i => read M F (front p z i))
      from funext fun i => congrArg (read M F) (eqF z i)]
  rw [← eqH] at g
  have large := ll u (leP b c)
  refine ⟨q,eqK,eqL,eqD.symm ▸ v,?_,sq_chain e (sq_le g large),eqF _,eqO _⟩
  intro z hz
  have r := hz.2
  rw [eqA] at r
  have m := sq_chain g r
  unfold sample
  rw [eqL,eqD,eqO,eqO]
  exact ⟨tail z hz.1 (sq_chain e (sq_le m large)),s z hz.1 (sq_le m (leP _ _)),
    (w _ (hub_mem q).1 (sq_le g (leQ _ _))).symm.trans (w _ hz.1 (sq_le m (leQ _ _)))⟩

end Trio
end IU641.FO
