import CohenAssembly.Localization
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

def everyRow (P : N M → N M → Real M → Prop) (x : Real M) :=
  ∀ i, ∃ t, P i t x

def finitePart (P : N M → N M → Real M → Prop) (w m t : N M) (x : Real M) :=
  InCyl x w ∧ ∀ i, i < m → P i t x

def highAt (P : N M → N M → Real M → Prop) (w m t : N M) :=
  lo w ≤ t ∧ pow t < stretch (size (finitePart P w m t) t) (quarter w)

def high (P : N M → N M → Real M → Prop) (w : N M) :=
  ∀ m, ∃ t, highAt P w m t

theorem everyR (u : Stages y P) : Region M (everyRow P) := by
  intro Γ C X x
  apply D.allN;apply D.exN
  exact stageVarD u (Num.norm (IU823FO.V.last C)).up (Num.norm (IU823FO.V.last _)) x.up.up

theorem finiteD (u : Stages y P) (w m : N M) : ChoiceDef M (finitePart P w m) := by
  intro Γ C I X t x
  apply D.and (inCylD x (Num.const _))
  apply D.allN
  let i := Num.norm (IU823FO.V.last C)
  exact (i.lt (Num.const _)).imp (stageVarD u i t.up x.up)

theorem finiteR (u : Stages y P) (w m t : N M) :
    Region M (finitePart P w m t) := fun x => finiteD u w m (Num.const t) x

theorem finiteL (u : Stages y P) (m : N M) (b : lo w ≤ t) :
    Local t (finitePart P w m t) :=
  fun _ _ a p => ⟨p.1.transfer (a.mono b),fun _ l => u.localAt _ _ _ _ a (p.2 _ l)⟩

theorem finite_grow (u : Stages y P) (w m : N M) : nested (finitePart P w m) :=
  fun h _ p => ⟨p.1,fun i l => u.grow _ _ _ h _ (p.2 i l)⟩

theorem high_grow (u : Stages y P) (q : highAt P w m t) (l : t ≤ h) :
    highAt P w m h := by
  obtain ⟨p,rfl⟩ := apart l
  have g := size_mono (finiteR u w m t) (finiteR u w m (plus t p)) (plus t p)
    (finite_grow u w m l)
  rw [size_scale (finiteR u _ _ _) (finiteL u m q.1)] at g
  refine ⟨ll q.1 l,?_⟩
  have a := stretch_lt p q.2
  rw [stretch_swap _ (quarter w)] at a
  rw [pow,stretch_assoc]
  exact tll a (stretch_mono _ g)

theorem every_approx (u : Stages y P) (a : InCyl x w) (q : everyRow P x) (m : N M) :
    ∃ t, finitePart P w m t x := by
  have d : SeqDef M (fun i t => P i t x) := fun i t => stageVarD u i t (RV.const _)
  obtain ⟨t,h⟩ := batch_bound (F:=fun i t => P i t x) d (fun _ _ _ l => u.grow _ _ _ l _) q m
  exact ⟨t,a,h⟩

theorem high_of_full (ad : AD M) (u : Stages y P)
    (a : Thin (fun x => InCyl x w ∧ ¬everyRow P x) (eighth w)) :
    high P w := by
  intro m
  let T x := InCyl x w ∧ everyRow P x
  have t : Region M T := fun z => (windowR _ z).and (everyR u z)
  obtain ⟨r,b⟩ := eventually_on ad (finiteD u w m) (finite_grow u w m) t
    (fun _ q => every_approx u q.1 q.2 _) (eighth w)
  let j := plus (lo w) r
  refine ⟨j,leP _ _,(total _ _).resolve_left ?_⟩
  intro bad
  have q := Reading.clopen_thin (finiteR u w m j) (finiteL u m (leP _ _)) bad
  have f : Thin (fun x => InCyl x w ∧ ¬finitePart P w m j x) (quarter w) := by
    apply (a.either b).sub
    rintro x ⟨g,d⟩
    by_cases l : everyRow P x
    · exact .inr ⟨⟨g,l⟩,fun z => d (finite_grow u w m (leQ _ _) _ z)⟩
    exact .inl ⟨g,l⟩
  apply window_large w
  apply (q.either f).sub
  intro x l
  exact (Classical.em (finitePart P w m j x)).imp id fun z => ⟨l,z⟩

def dropRow (P : N M → N M → Real M → Prop) (m : N M) (x : Real M) :=
  ∃ i, i < m ∧ ∀ t, ¬P i t x

theorem dropD (u : Stages y P) : ChoiceDef M (dropRow P) := by
  intro Γ C I X m x
  apply D.exN
  let i := Num.norm (IU823FO.V.last C)
  apply D.and (i.lt m.up)
  apply D.allN
  exact (stageVarD u i.up (Num.norm (IU823FO.V.last _)) x.up.up).neg

theorem high_not_small (ad : AD M) (u : Stages y P) (g : high P w) :
    ¬Thin (fun x => InCyl x w ∧ everyRow P x) (eighth w) := by
  intro a
  let T x := InCyl x w ∧ ¬everyRow P x
  have t : Region M T := fun z => (windowR _ z).and (everyR u z).neg
  have b : nested (dropRow P) := fun h _ ⟨i,l,r⟩ => ⟨i,tll l h,r⟩
  obtain ⟨r,q⟩ := eventually_on ad (dropD u) b t (by
    intro x p
    obtain ⟨i,e⟩ : ∃ i, ∀ t, ¬P i t x := by simpa [everyRow] using p.2
    exact ⟨S i,i,next _,e⟩) (eighth w)
  obtain ⟨j,l,h⟩ := g r
  apply nlt _ h
  apply clopen_price (finiteR u _ _ _) (finiteL u _ l)
  apply (a.either q).sub
  intro x p
  by_cases z : everyRow P x
  · exact .inl ⟨p.1,z⟩
  exact .inr ⟨⟨p.1,z⟩,fun ⟨i,l,w⟩ => w j (p.2 i l)⟩

end CohenAssembly
