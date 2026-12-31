import Edge.Preimage
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted LeastPredecessor.Internal
noncomputable section
namespace Edge
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {F H : Real M → Prop}
open Classical Computes
open FirstJump.Minima.Internal IU8114.Finite
set_option maxHeartbeats 2500000
set_option maxRecDepth 3000

theorem atomD (e : N M) (P : Real M) (b : RV A x) (c : RV A y) :
    D A (fun z => atom e P (x z) (y z)) := by
  apply D.congr (p:=fun z => ∀ n, ∃ t, trial e P (x z) n t (y z))
  · apply D.allN
    apply D.exN
    exact LeastPredecessor.Internal.trialD (Num.const _) (RV.const _) b.up.up
      (Num.norm (IU823FO.V.last A)).up (Num.norm (IU823FO.V.last A.up)) c.up.up
  exact fun _ => atom_iff.symm

theorem boundedR (e : N M) (P : Real M) (k : N M) : Region M (bounded e P k) := by
  intro Γ A x b
  apply D.congr (p:=fun z => ∀ t, ¬ cross e P k t (x z))
  · apply D.allN
    exact (CohenInternal.stageVarD (cross_stages e P) (Num.const _)
      (Num.norm (IU823FO.V.last A)) b.up).neg
  exact fun _ => ⟨fun h n t l v => h t ⟨n,ltS.mpr l,v⟩,fun h t ⟨n,l,v⟩ => h n t (ltS.mp l) v⟩

def pull (e : N M) (P : Real M) (F : Real M → Prop) (V : Real M) :=
  ∃ X, atom e P X V ∧ F X

theorem pullR (e : N M) (P : Real M) (d : Region M F) : Region M (pull e P F) := by
  intro Γ A y c
  apply D.exR
  let z := RV.view (IU823FO.V.last A)
  exact (atomD _ _ z c.up).and (d z)

theorem uniform_hit (ad : AD M) (e : N M) (P : Real M) (d : Region M F)
    (a : ∀ X, F X → OpenAt U k X) (l : N M) :
    ∃ n, Thin (fun V => pull e P F V ∧ ¬pull e P (fun X => F X ∧ stage U k n X) V) l := by
  let W n V := pull e P F V → pull e P (fun X => F X ∧ stage U k n X) V
  have r : ChoiceDef M W := by
    intro Γ A i y b c
    apply (pullR e P d c).imp
    apply D.exR
    let z := RV.view (IU823FO.V.last A)
    exact (atomD _ _ z c.up).and ((d z).and (stageD (RV.const _) (Num.const _) b.up z))
  have m : nested W := by
    intro i j q V h b
    obtain ⟨X,t,p,s⟩ := h b
    exact ⟨X,t,p,stage_mono q _ s⟩
  have v (V) : ∃ n, W n V := by
    by_cases h : pull e P F V
    · obtain ⟨X,b,c⟩ := h
      obtain ⟨n,p⟩ := (covered _ _ _).mp (a _ c)
      exact ⟨n,fun _ => ⟨X,b,c,p⟩⟩
    exact ⟨0,fun p => (h p).elim⟩
  obtain ⟨n,h⟩ := eventual_all ad r m v l
  exact ⟨n,h.sub fun _ p q => p.2 (q p.1)⟩

theorem uniform_time (ad : AD M) (e : N M) (P : Real M) (d : Region M F) (n l : N M) :
    ∃ t, n ≤ t ∧ Thin (fun V => pull e P F V ∧ ¬∃ X, trial e P X n t V ∧ F X) l := by
  let W t V := pull e P F V → ∃ X, trial e P X n t V ∧ F X
  have r : ChoiceDef M W := by
    intro Γ A i y b c
    apply (pullR e P d c).imp
    apply D.exR
    let z := RV.view (IU823FO.V.last A)
    exact (LeastPredecessor.Internal.trialD (Num.const _) (RV.const _) z
      (Num.const _) b.up c.up).and (d z)
  have m : nested W := by
    intro i j q V h b
    obtain ⟨X,t,p⟩ := h b
    exact ⟨X,writes.grow t q,p⟩
  have v (V) : ∃ t, W t V := by
    by_cases h : pull e P F V
    · obtain ⟨X,b,c⟩ := h
      obtain ⟨t,p⟩ := Runs.prefix b n
      exact ⟨t,fun _ => ⟨X,p,c⟩⟩
    exact ⟨0,fun p => (h p).elim⟩
  obtain ⟨t,h⟩ := eventual_all ad r m v l
  exact ⟨_,leP n t,h.sub fun V p q => p.2 (m (leQ n t) V q p.1)⟩

/-- An arbitrary null region stays null on the part of a program's
output graph satisfying a single prefix density bound. -/
theorem pull_null (ad : AD M) (e : N M) (P : Real M) (k : N M)
    (d : Region M F) (a : ∀ l, Thin F l) (l : N M) :
    Thin (pull e P (fun X => bounded e P k X ∧ F X)) l := by
  let G X := bounded e P k X ∧ F X
  have g : Region M G := fun x => (boundedR e P k x).and (d x)
  let j := plus k (S (S l))
  obtain ⟨U,q,b⟩ := a j
  obtain ⟨n,w⟩ := uniform_hit ad e P g (fun _ c => b _ c.2) (S l)
  obtain ⟨t,r,h⟩ := uniform_time ad e P (F:=fun X => G X ∧ stage U j n X)
    (fun x => (g x).and (stageR _ _ _ x)) n (S (S l))
  have p : Thin (paid e P k n t (stage U j n)) (S (S l)) := by
    apply Reading.clopen_thin (paidR _ _ _ _ _ (stageR _ _ _)) (paidL _ _ _ _ _ _)
    apply ll (stretch_mono _ (paid_price e P k (stageR _ _ _) (stageL _ _ _) r))
    rw [← stretch_assoc]
    exact ll (stretch_mono j (size_mono (stageR _ _ _) (stageR _ _ _) t
      (stage_mono r))) ((bound_iff _ _).mp q t)
  apply (w.either (h.either p)).sub
  intro V v
  by_cases u : pull e P (fun X => G X ∧ stage U j n X) V
  · right
    by_cases f : ∃ X, trial e P X n t V ∧ G X ∧ stage U j n X
    · obtain ⟨X,c,s,z⟩ := f
      exact .inr ⟨X,c,z,s.1 n t r⟩
    exact .inl ⟨u,f⟩
  exact .inl ⟨v,u⟩

end Edge
