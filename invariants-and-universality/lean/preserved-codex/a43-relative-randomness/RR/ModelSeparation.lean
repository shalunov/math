import RR.ModelTrial
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Representation
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {P : Real M → Prop} {R E U : Real M} {m k b t i : N M}
variable {g : Real M → Real M} {p q : Op M}

theorem finite_union_bound {F : N M → Real M → Prop}
    (a : Region M P) (l : Local m P)
    (y : ChoiceDef M F) (o : ∀ i, Overt (F i))
    (d : ∀ j n, j ≤ n → ∀ x, F j x → F n x)
    (c : ∀ x, P x → ∃ j, F j x) : ∃ n, ∀ x, P x → F n x := by
  let w := (Num.norm (V.root M)).hi
  obtain ⟨W,v⟩ := mark_set (fun _ r => lo r = m ∧ P (sample r))
    ((w.lo.eq (Num.const m)).and (a (sampleD w)))
  obtain ⟨V,b⟩ := mark_set (M:=M) (fun _ r => ∀ x, InCyl x r → F (lo r) x) (by
    apply allR
    let x := RV.view (V.last (base M))
    exact (inCylD x w.up).imp (y w.lo.up x))
  have e (r) : stage W 0 m r ↔ P r := by
    constructor
    · rintro ⟨z,_,s,t⟩
      obtain ⟨j,u⟩ := (v _ _).mp s
      apply l _ _ _ u
      rw [← j]
      exact fun i q => (sample_mem _ _ q).trans (t _ q).symm
    intro s
    have t : lo (Cyl r m) = m := by rw [Cyl,lo_tab]
    exact ⟨_,.inl t,(v _ _).mpr ⟨t,l _ _ (agreeCyl (sample_mem _)) s⟩,own r m⟩
  have full (r) (u : stage W 0 m r) : OpenAt V 0 r := by
    obtain ⟨j,h⟩ := c _ ((e _).mp u)
    obtain ⟨n,g⟩ := o j r h
    refine ⟨_,(b _ _).mpr ?_,own r (plus j n)⟩
    intro x t
    rw [Cyl,lo_tab]
    exact d _ _ (leP j n) _ (g _ ((agreeCyl t).mono (leQ _ _)))
  obtain ⟨n,s⟩ := finite_cover full
  refine ⟨n,fun x h => ?_⟩
  obtain ⟨z,t,y,r⟩ := s _ ((e _).mpr h)
  exact d _ _ t x ((b _ _).mp y _ r)

theorem visible_union {F : N M → Real M → Prop}
    (h : Envelope P U k b m) (y : ChoiceDef M F) (o : ∀ i, Overt (F i))
    (d : ∀ j n, j ≤ n → ∀ x, F j x → F n x)
    (c : ∀ x, P x → ∃ j, F j x) :
    ∃ n, VisibleMass U m k b (F n) := by
  have e : Region M (fun x => ∃ j, F j x) := by
    intro Γ A x v
    exact D.exN (y (Num.norm (V.last A)) v.up)
  have u : Overt (fun x => ∃ j, F j x) := by
    rintro x ⟨j,q⟩
    obtain ⟨m,v⟩ := o _ _ q
    exact ⟨m,fun _ g => ⟨j,v _ g⟩⟩
  obtain ⟨n,A,a,l,p,z⟩ := visible_cover h e u c
  obtain ⟨t,r⟩ := finite_union_bound a l y o d (fun x f => (p _ f).2)
  exact ⟨t,n,A,a,l,fun x f => ⟨(p _ f).1,r _ f⟩,z⟩

def splits (R : Real M) (p q : Op M) :=
  ∀ i, (Hits p R i ↔ ∃ n, Hits q R (cp i (cp n 0))) ∧
    ∀ n, (Hits q R (cp i (cp n 0)) → ¬Hits q R (cp i (cp n 1))) ∧
      (¬Hits p R i → Hits q R (cp i (cp n 1)))

def refineOp (θ ψ : Op M) (m t k b : N M) (p : Op M) :=
  massTest (OpenMass.chain (ballot (OpenMass.chain p ψ)) θ) m t k b

def report (θ ψ p : Op M) (R : Real M) (i n z : N M) (x : Real M) :=
  Hits (OpenMass.chain (ballot (OpenMass.chain p ψ)) θ) (data R x) (cp i (cp n z))

theorem report_iff (θ ψ p : Op M) (R : Real M) (i n z : N M) (x : Real M) :
    report θ ψ p R i n z x ↔
      vote (OpenMass.chain p ψ) (Listing.run θ (data R x)) i n z := by
  rw [report,← listed,OpenMass.chain_run,listed]
  rfl

theorem split_lemma (θ ψ : Op M) (h : Envelope P U k b m)
    (u : ∀ r, Mask t (Cyl r m) ↔ stage U 0 m r)
    (z : ∀ x, P x → ∃ y, Listing.run θ (data R x) = Listing.graph y ∧
      Listing.run ψ (Listing.graph y) = R) (p : Op M) :
    splits R p (refineOp θ ψ m t k b p) := by
  intro i
  let a := OpenMass.chain p ψ
  let F := fun n => report θ ψ p R i n 0
  let G := fun n => report θ ψ p R i n 1
  have eq (n z) : Hits (refineOp θ ψ m t k b p) R (cp i (cp n z)) ↔
      VisibleMass U m k b (report θ ψ p R i n z) := massTest_spec _ _ _ _ _ u
  have d : ChoiceDef M F := fun n x =>
    hitsD _ (dataD R x) ((Num.const _).cp (n.cp (Num.const _)))
  have o (n) : Overt (F n) := hits_open _ _ _
  have v (j n) (l : j ≤ n) (x) (y : F j x) : F n x :=
    (report_iff _ _ _ _ _ _ _ _).mpr (vote_grows ((report_iff _ _ _ _ _ _ _ _).mp y) l)
  have agree (x) (r : P x) : (Hits p R i ↔ ∃ n, F n x) ∧ ∀ n, G n x ↔ ¬F n x := by
    obtain ⟨Y,b,w⟩ := z x r
    have l : Hits p R i ↔ Hits a (Listing.graph Y) i := by
      unfold a
      rw [← listed,← listed,OpenMass.chain_run,w]
    simp only [F,G,report_iff,b,(vote_graph _ _ _ _).1,(vote_graph _ _ _ _).2]
    exact ⟨l.trans (trial_iff _ _ _),fun _ => True.intro⟩
  have pair (n) : (Hits (refineOp θ ψ m t k b p) R (cp i (cp n 0)) →
      ¬Hits (refineOp θ ψ m t k b p) R (cp i (cp n 1))) ∧
      (¬Hits p R i → Hits (refineOp θ ψ m t k b p) R (cp i (cp n 1))) := by
    rw [eq,eq]
    refine ⟨fun j l => visible_exclusive h j l (fun x s f g =>
      ((agree x s).2 n).mp g f),fun no => ?_⟩
    apply visible_cover h (fun x => hitsD _ (dataD R x) (Num.const _)) (hits_open _ _ _)
    exact fun x s => ((agree x s).2 n).mpr (fun a => no ((agree x s).1.mpr ⟨n,a⟩))
  refine ⟨⟨?_,?_⟩,pair⟩
  · intro r
    obtain ⟨n,f⟩ := visible_union h d o v (fun x a => (agree x a).1.mp r)
    exact ⟨n,(eq _ _).mpr f⟩
  rintro ⟨n,f⟩
  exact not_not.mp (fun g => (pair n).1 f ((pair n).2 g))

end RR.Internal.Representation
