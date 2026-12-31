import CohenAssembly.Category
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace CohenAssembly
open LeastPredecessor.Internal
open Classical Computes RR.Internal FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {Γ : Type u} {C : Ctx M Γ} {o a b c f : Fn M}
variable {x y A B U V W r s K G : Real M} {i j k l n m d w v h t q : N M}
open IU8114.Finite

variable {P : N M → N M → Real M → Prop} {e : N M}
open CohenInternal
open RR.Internal.Listing.Lottery.Shift
variable {a₀ b₀ u₀ p₀ : N M} {α β γ δ ε ζ η : Fn M}

def sought (e d a : N M) (B : Real M) (c l w m u v i h : N M) :=
  finer v u → ∃ p, p < h ∧ InCyl (sample p) v ∧ largeAt e d a B (sample p) l w m c i h

theorem soughtPC (e d a : N M) {X : N M → Real M} (b : Digits A X)
    (c : N M) (l : Computes (bit A) α) (w : Computes (bit A) β) (m : Computes (bit A) γ)
    (u : Computes (bit A) δ) (v : Computes (bit A) ε) (i : Computes (bit A) ζ) (h : Computes (bit A) η) :
    Check (bit A) (fun j => sought e d a (X j) c (α j) (β j) (γ j) (δ j) (ε j) (ζ j) (η j)) := by
  have z : Check (bit A) (fun j => ∃ p, p < η j ∧ InCyl (sample p) (ε j) ∧
      largeAt e d a (X j) (sample p) (α j) (β j) (γ j) c (ζ j) (η j)) := by
    apply checkSome _ h
    exact (inCylPC ident.right (v.ap ident.left)).both (largeAtPC e d a (b.pre ident.left)
      (Digits.word ident.right) (l.ap ident.left) (w.ap ident.left) (m.ap ident.left)
      c (i.ap ident.left) (h.ap ident.left))
  apply ((finerPC v u).both z.neg).neg.congr
  intro j
  exact ⟨fun x y => not_not.mp fun q => x ⟨y,q⟩,fun x p => p.2 (x p.1)⟩

theorem seek_iff (e d a : N M) (B : Real M) (c l w m u : N M) :
    (∀ r, ∃ t, sought e d a B c l w m u (lo r) (hi r) t) ↔ thick e d a B c l w m u := by
  rw [thick_iff]
  constructor
  · intro g v i h
    obtain ⟨t,p⟩ := g (cp v i)
    rw [lo_cp,hi_cp] at p
    obtain ⟨s,_,q,b⟩ := p h
    exact ⟨_,q,t,b⟩
  intro g r
  by_cases p : finer (lo r) u
  · obtain ⟨x,b,t,y⟩ := g _ (hi r) p
    let q := plus (lo (lo r)) t
    let s := Cyl x q
    refine ⟨plus (S s) t,fun _ => ⟨s,tll (next _) (leP _ _),?_,?_⟩⟩
    · exact b.transfer ((sample_agrees x q).mono (leP _ _))
    exact largeAt_grow (largeAt_change (same _ _) ((sample_agrees x q).mono (leQ _ _)) y) (leQ _ _)
  exact ⟨0,fun q => (p q).elim⟩

/-- n packs the level and the initial word. w is the candidate extension.
The outer witness carries a density subcylinder and a tail threshold. -/
def projection (e d a c : N M) (z h : N M) (B : Real M) :=
  let n := lo z
  let w := lo (hi z)
  let p := lo (hi (hi z))
  let r := hi (hi (hi z))
  finer w (hi n) ∧ finer (lo p) w ∧
    sought e d a B c (rankCost n) w (hi p) (lo p) (lo r) (hi r) h

def candidate (e d a : N M) (B : Real M) (c n w : N M) :=
  finer w (hi n) ∧ ∃ u m, finer u w ∧ thick e d a B c (rankCost n) w m u

theorem projection_stages (e d a c : N M) :
    Stages (Listing.blank M) (projection e d a c) := by
  constructor
  · rintro n t x y h ⟨g,f,k⟩
    refine ⟨g,f,?_⟩
    intro b
    obtain ⟨p,r,z,q⟩ := k b
    exact ⟨p,r,z,largeAt_change h (same _ _) q⟩
  · rintro n t h g z ⟨b,f,k⟩
    refine ⟨b,f,?_⟩
    intro y
    obtain ⟨p,r,v,q⟩ := k y
    exact ⟨p,tll r g,v,largeAt_grow q g⟩
  let z := (@ident M (bit (Listing.blank M))).left
  let n := z.left
  let w := z.right.left
  let p := z.right.right.left
  let r := z.right.right.right
  exact (finerPC w n.right).both ((finerPC p.left w).both
    (soughtPC _ _ _ (Digits.word ident.right.right) c (n.left.add n.right.succ) w
      p.right p.left r.left r.right ident.right.left))

theorem projection_iff (e d a : N M) (B : Real M) (c n w : N M) :
    picked (projection e d a c) n B w ↔ candidate e d a B c n w := by
  simp only [picked,projection,lo_cp,hi_cp]
  constructor
  · rintro ⟨p,g⟩
    obtain ⟨_,b,h,_⟩ := g 0
    refine ⟨b,lo p,hi p,h,(seek_iff _ _ _ _ _ _ _ _ _).mp ?_⟩
    intro i
    obtain ⟨t,_,_,v⟩ := g i
    exact ⟨t,v⟩
  rintro ⟨b,u,m,h,r⟩
  refine ⟨cp u m,fun i => ?_⟩
  obtain ⟨t,v⟩ := (seek_iff _ _ _ _ _ _ _ _ _).mpr r i
  exact ⟨t,b,by rw [lo_cp];exact h,by rw [lo_cp,hi_cp];exact v⟩

theorem candidates_effective (e d a c : N M) :
    ∃ P, Stages (Listing.blank M) P ∧
      ∀ n B w, picked P n B w ↔ candidate e d a B c n w :=
  ⟨_,projection_stages _ _ _ _,fun _ _ _ => projection_iff _ _ _ _ _ _ _⟩

end CohenAssembly
