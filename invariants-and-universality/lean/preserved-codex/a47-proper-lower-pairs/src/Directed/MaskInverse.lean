import Directed.MaskCompact
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace MaskRead
open RR.Internal.Consumer RR.Internal.Listing.Path
variable {D : Real M → Prop} {F : Real M → Real M}
variable {L : Engine M} {r : Op M}
set_option maxHeartbeats 1800000
variable {T : N M → Real M → Real M}

def Separates (D : Real M → Prop) (k : N M) (T : N M → Real M → Real M) :=
  ∀ x y, D x → D y → ∀ i j, i < k → j < k → T i x = T j y → i = j ∧ x = y

def Represents (U : Real M) (b : N M) (C : Real M) (T : N M → Real M → Real M) :=
  ∀ x, ¬ OpenAt U b x → ∀ i a p, bit (T i x) a = p ↔ OpenAt C (cp i (cp a p)) x

def Reflects (U : Real M) (b : N M) (T : N M → Real M → Real M) (i j t n : N M) :=
  ∀ x y, ¬OpenAt U b x → ¬OpenAt U b y → Agree (T i x) (T j y) n → i = j ∧ Agree x y t

variable {b₀ : N M}

theorem inverse_pair (v : Represents U b₀ C T)
    (p : Separates (fun x => ¬OpenAt U b₀ x) k T) (a : i < k) (f : j < k)
    (t : N M) : ∃ n, Reflects U b₀ T i j t n := by
  have h (x y) : ∃ n, separate U b₀ C i j t n x y := by
    by_cases l : OpenAt U b₀ x
    · obtain ⟨n,e⟩ := (covered ..).mp l
      exact ⟨n,.inl e⟩
    by_cases r : OpenAt U b₀ y
    · obtain ⟨n,e⟩ := (covered ..).mp r
      exact ⟨n,.inr (.inl e)⟩
    by_cases e : T i x = T j y
    · obtain ⟨g,u⟩ := p x y l r _ _ a f e
      exact ⟨t,.inr (.inr (.inl ⟨refl _,g,by rw [u];exact fun _ _ => rfl⟩))⟩
    obtain ⟨d,g⟩ := not_forall.mp (mt (Real.by_bit (r:=T i x) (s:=T j y)) e)
    obtain ⟨m,z⟩ := (covered ..).mp ((v _ l i d _).mp rfl)
    obtain ⟨n,w⟩ := (covered ..).mp ((v _ r j d _).mp rfl)
    exact ⟨plus (S d) (plus m n),.inr (.inr (.inr
      ⟨d,tll (next d) (leP _ _),_,_,g,stage_mono (ll (leP _ _) (leQ _ _)) _ z,
        stage_mono (ll (leQ _ _) (leQ _ _)) _ w⟩))⟩
  obtain ⟨n,z⟩ := pair_compact (separateD U b₀ C i j t)
    (separate_local U b₀ C i j t) (separate_mono U b₀ C i j t) h
  refine ⟨n,fun x y u w q => ?_⟩
  rcases z x y with e|e|⟨_,e,y⟩|⟨a,b,r,s,f,o,l⟩
  · exact (u (stage_open _ e)).elim
  · exact (w (stage_open _ e)).elim
  · exact ⟨e,y⟩
  have t := (v _ u i a r).mpr (stage_open _ o)
  have j := (v _ w j a s).mpr (stage_open _ l)
  exact (f (t.symm.trans ((q a b).trans j))).elim

theorem reflectsD (h : FamilyD M T) (U : Real M) (b₀ k t : N M) :
    SeqDef M (fun s n => lo s < k → hi s < k → Reflects U b₀ T (lo s) (hi s) t n) := by
  intro Γ A _ _ s n
  apply IU823FO.D.imp (s.lo.lt (Num.const k))
  apply IU823FO.D.imp (s.hi.lt (Num.const k))
  apply IU823FO.D.allR
  apply IU823FO.D.allR
  let x := (RV.view (V.last A)).up
  let y := RV.view (V.last A.up)
  apply IU823FO.D.imp (openR U b₀ x).neg
  apply IU823FO.D.imp (openR U b₀ y).neg
  exact (agreeD (h s.up.up.lo x) (h s.up.up.hi y) n.up.up).imp
    ((s.up.up.lo.eq s.up.up.hi).and (agreeD x y (Num.const t)))

theorem inverse_all (h : FamilyD M T) (v : Represents U b₀ C T)
    (p : Separates (fun x => ¬OpenAt U b₀ x) k T) (t : N M) :
    ∃ n, ∀ i j, i < k → j < k → Reflects U b₀ T i j t n := by
  let L := fun s n => lo s < k → hi s < k → Reflects U b₀ T (lo s) (hi s) t n
  have l : SeqDef M L := reflectsD h U b₀ k t
  let f := fun i => minim (L i)
  have z : Inside f := graph_exists (minD (P:=fun x => L (asN M x))
    (l (Num.norm (V.root M)).up (Num.norm (V.last _))))
  obtain ⟨m,y⟩ := finite_bound z (S (cp k k))
  refine ⟨m,fun i j a b x w u r q => ?_⟩
  have g := y (cp i j) (ltS.mpr (cpMono (le_of_lt a) (le_of_lt b)))
  obtain ⟨n,e⟩ := inverse_pair v p a b t
  have k₀ : ∃ n, L (cp i j) n := ⟨n,by simp only [L,lo_cp,hi_cp];exact fun _ _ => e⟩
  have o : L (cp i j) (f (cp i j)) := (min_spec (l.row _) k₀).1
  simp only [L,lo_cp,hi_cp] at o
  exact o a b x w u r (q.mono g)

end MaskRead

end Directed
