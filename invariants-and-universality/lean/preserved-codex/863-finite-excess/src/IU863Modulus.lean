import IU863Panel
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option maxRecDepth 4800

open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU863.Labels
universe u
variable {M : Model.{u}}
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {x y z : Γ → Real M} {f g : Γ → M.obj}

namespace Prefix
variable {G : M.obj} {C E U a b : Real M} {n m k j : N M}
variable {I : Real M → Fn M}

structure Patch (G : M.obj) (C E U : Real M) (I : Real M → Fn M)
    (n k : N M) : Prop where
  graph : Borel G C
  fibers : CountableFibers E G n
  good : ∀ a, Domain U k a → Good E a
  cont : ∀ i, ConstantNear (Domain U k) (fun a => panel G C E I a i)

theorem domainD (U : Real M) (k : N M) (v : RV A x) :
    D A (fun t => Domain U k (x t)) := (openD (RV.const _) (Num.const _) v).neg

theorem closed_domain (p : ∀ m, ∃ b, Domain U k b ∧ Agree a b m) : Domain U k a := by
  intro h
  obtain ⟨m,l⟩ := openO _ _ a h
  obtain ⟨b,d,t⟩ := p m
  exact d (l _ t)

def Diverge (G : M.obj) (C E U : Real M) (I : Real M → Fn M)
    (k i m : N M) (a b : Real M) :=
  Domain U k a ∧ Domain U k b ∧ label G C E a i = label G C E b i ∧
    Agree (recd G a i) (recd G b i) m ∧ I a i ≠ I b i

theorem divergeD (G : M.obj) (C E U : Real M) (v : Numeric M I) (k : N M)
    {j : Γ → N M} (p : Num A i) (q : Num A j) (r : RV A x) (s : RV A y) :
    D A (fun t => Diverge G C E U I k (i t) (j t) (x t) (y t)) :=
  (domainD _ _ r).and ((domainD _ _ s).and (((labelD _ _ _ r p).eq
    (labelD _ _ _ s p)).and ((agreeD (recdD _ r p) (recdD _ s p) q).and
      (D.notEq ((v r p).eq (v s p))))))

theorem Patch.constant (p : Patch G C E U I n k) (d : Domain U k a) (i j : N M) :
    ∃ m, ∀ b, Domain U k b → Agree a b m →
      bit (recd G a i) j = bit (recd G b i) j ∧
      label G C E a i = label G C E b i ∧ I a i = I b i := by
  obtain ⟨m,e⟩ := p.cont (cp i j) a d
  refine ⟨m,fun b h v => ?_⟩
  have t := e _ h v
  simp only [panel,lo_cp,hi_cp] at t
  exact ⟨(cp_inj t).1,cp_inj (cp_inj t).2⟩

theorem Patch.bounded (p : Patch G C E U I n k) (i : N M) :
    ∃ m, ∀ a, Domain U k a → label G C E a i < m := by
  apply Classical.byContradiction
  intro t
  let F := fun m a => Domain U k a ∧ m ≤ label G C E a i
  have e (m) : ∃ a, F m a := by
    apply Classical.byContradiction
    exact fun h => t ⟨m,fun a d => (split_lt _ _).resolve_right (fun q => h ⟨a,d,q⟩)⟩
  have d : ChoiceDef M F := fun j x => (domainD _ _ x).and (j.le
    (labelD _ _ _ x (Num.const _)))
  obtain ⟨a,r⟩ := compact d (fun _ _ l _ h => ⟨h.1,ll l h.2⟩) e
  have l : Domain U k a := closed_domain (fun m => by
    obtain ⟨b,v,h⟩ := r m; exact ⟨b,v.1,h⟩)
  obtain ⟨m,u⟩ := p.constant l i 0
  let z := label G C E a i
  obtain ⟨b,⟨v,q⟩,h⟩ := r (S (plus m z))
  have w : z = label G C E b i := (u b v (h.mono (ll (leP _ _) (.inr (next _))))).2.1
  exact nlt (leQ m z) (Sle.mp (ll q (.inl w.symm)))

theorem Patch.width (p : Patch G C E U I n k) (v : Numeric M I) (e : j < n) :
    ∃ m, ∀ a b, ¬ Diverge G C E U I k j m a b := by
  apply Classical.byContradiction
  intro t
  have h (m) : ∃ a b, Diverge G C E U I k j m a b :=
    Classical.byContradiction (fun l => t ⟨m,fun a b r => l ⟨a,b,r⟩⟩)
  obtain ⟨a,b,u⟩ := compact_pair (P:=Diverge G C E U I k j)
    (fun m x y => divergeD _ _ _ _ v k (Num.const _) m x y)
    (fun _ _ l _ _ r => ⟨r.1,r.2.1,r.2.2.1,r.2.2.2.1.mono l,r.2.2.2.2⟩) h
  have da : Domain U k a := closed_domain (fun m => by
    obtain ⟨x,_,r,f,_⟩ := u m; exact ⟨x,r.1,f⟩)
  have db : Domain U k b := closed_domain (fun m => by
    obtain ⟨_,y,r,_,f⟩ := u m; exact ⟨y,r.2.1,f⟩)
  have same (z : N M) : bit (recd G a j) z = bit (recd G b j) z ∧
      label G C E a j = label G C E b j ∧ I a j ≠ I b j := by
    obtain ⟨m,w⟩ := p.constant da j z
    obtain ⟨l,y⟩ := p.constant db j z
    obtain ⟨r,s,⟨g,k',d,c,f⟩,q,h⟩ := u (S (plus (plus m l) z))
    obtain ⟨v₁,v₂,v₃⟩ := w r g (q.mono (ll (ll (leP _ _) (leP _ _)) (.inr (next _))))
    obtain ⟨w₁,w₂,w₃⟩ := y s k' (h.mono (ll (ll (leQ _ _) (leP _ _)) (.inr (next _))))
    exact ⟨v₁.trans ((c _ (ltS.mpr (leQ _ _))).trans w₁.symm),
      v₂.trans (d.trans w₂.symm),fun q => f (v₃.symm.trans (q.trans w₃))⟩
  have q : recd G a j = recd G b j := Real.by_bit (fun z => (same z).1)
  have r := (numbered_inverse p.graph p.fibers _ _ _ (tagged p.graph (p.good a da) e)).1
  have s := (numbered_inverse p.graph p.fibers _ _ _ (tagged p.graph (p.good b db) e)).1
  change Chart.recover G C E (recd G a j) (label G C E a j) = a at r
  rw [q,(same 0).2.1] at r
  exact (same 0).2.2 (congrArg (fun t => I t j) (r.symm.trans s))

def WorksAt (G : M.obj) (C E U : Real M) (I : Real M → Fn M) (k i m : N M) :=
  (∀ a, Domain U k a → label G C E a i < m) ∧
  ∀ a b, ¬ Diverge G C E U I k i m a b

theorem worksAtD (G : M.obj) (C E U : Real M) (v : Numeric M I) (k : N M)
    {j : Γ → N M} (p : Num A i) (q : Num A j) :
    D A (fun t => WorksAt G C E U I k (i t) (j t)) := by
  let a := RV.view (V.last A)
  exact (allR ((domainD U k a).imp ((labelD G C E a p.up).lt q.up))).and
    (allR (allR (divergeD _ _ _ _ v k p.up.up q.up.up a.up (RV.view (V.last _))).neg))

theorem WorksAt.upward {l : N M} (h : WorksAt G C E U I k j m) (e : m ≤ l) :
    WorksAt G C E U I k j l :=
  ⟨fun _ d => tll (h.1 _ d) e,fun a b r => h.2 a b
    ⟨r.1,r.2.1,r.2.2.1,r.2.2.2.1.mono e,r.2.2.2.2⟩⟩

theorem Patch.common (p : Patch G C E U I n k) (v : Numeric M I) :
    ∃ m, ∀ i, i < n → WorksAt G C E U I k i m := by
  suffices ∀ l : N M, l ≤ n → ∃ m, ∀ i, i < l → WorksAt G C E U I k i m
    from this n (refl _)
  intro l
  apply D.ind (r:=fun l => l ≤ n → ∃ m, ∀ i, i < l → WorksAt G C E U I k i m) _ _ _ l
  · let t := Num.norm (V.root M)
    apply D.imp (t.le (Num.const _))
    apply D.exN; apply D.allN
    let q := Num.norm (V.last (base M).up)
    exact (q.lt t.up.up).imp (worksAtD _ _ _ _ v k q (Num.norm (V.last _)).up)
  · exact fun _ => ⟨0,fun i h => (lt0 _ h).elim⟩
  intro i h t
  obtain ⟨m,y⟩ := h (.inr (Sle.mp t))
  obtain ⟨u,a⟩ := p.width v (Sle.mp t)
  obtain ⟨w,b⟩ := p.bounded i
  have r : WorksAt G C E U I k i (plus u w) :=
    ⟨fun _ d => tll (b _ d) (leQ _ _),fun x z h => a x z
      ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1.mono (leP _ _),h.2.2.2.2⟩⟩
  refine ⟨plus m (plus u w),fun j q => ?_⟩
  rcases ltS.mp q with rfl|f
  · exact r.upward (leQ _ _)
  exact (y _ f).upward (leP _ _)
end Prefix

end IU863.Labels
end
