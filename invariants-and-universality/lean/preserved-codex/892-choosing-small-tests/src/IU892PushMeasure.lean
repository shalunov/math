import IU892NormalizedNull
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
noncomputable section
namespace IU892Transfer
open IU.SmallTests IU.SmallTests.DMeasure
open IU823FO (N S plus)
universe u
variable {X : Type u} [L.Structure X] {w c mu f g F G a b d v x y z i j k m n t s u' H U V R T : X}
variable (Z : ZF X) (hw : Omega w) (hc : CantorSpace c w) (hm : Probability mu c w)
local notation "B" => native Z hw

open IU.SmallTests.Grouped IU.SmallTests.Paste
open IU821FO (pow pow_pos)
variable {J A W P K h : X} (ad : AD w)
variable {Q X' L Y D' : X}

open IU823FO (leP leQ ll ltS Sle nlt split_lt total refl next trans tll llt)
variable {o r p q l E D₀ ν κ : X}

def Push (mu ν f c w : X) := Probability ν c w ∧ ∀ a b, BorelSet a c w →
    Pre f a b → ∀ r, Get ν a r ↔ Get mu b r

include Z hw hm in
theorem push_exists (full : FullOn mu d c w) (hf : MapTo f d c) (rd : ReadsWords f c w) :
    ∃ ν, Push mu ν f c w := by
  obtain ⟨s,hs,h,cut,empty,unit,add,cont⟩ := id hm
  have pull := fun {a b} (ba : BorelSet a c w) (p : Pre f a b) =>
    pull_borel Z hf full.1 rd ba p
  obtain ⟨ν,g,r⟩ := build Z s (fun v =>
    ∃ b, Pre (v (par f)) (v fstV) b ∧ Get (v (par mu)) b (v sndV))
    (by apply D.ex; apply D.conj; apply preD; apply D.Get)
    (by intro a e
        obtain ⟨b,p⟩ := pre_exists Z hf.1 a
        obtain ⟨r,t⟩ := h.2.1 _ ((hs _).mpr (pull ((hs _).mp e) p))
        refine ⟨r,⟨b,p,t⟩,?_⟩
        rintro r' ⟨b',p',t'⟩
        obtain rfl := Pre.ext Z p' p
        exact h.2.2 _ _ _ t' t)
  change ∀ a x, Get ν a x → ∃ b, Pre f a b ∧ Get mu b x at r
  have back (a b) (ba : BorelSet a c w) (p : Pre f a b) (x) :
      Get ν a x ↔ Get mu b x := by
    obtain ⟨t,e⟩ := g.2.1 _ ((hs _).mpr ba)
    obtain ⟨b',p',y⟩ := r _ _ e
    obtain rfl := Pre.ext Z p' p
    exact ⟨fun z => g.2.2 _ _ _ e z ▸ y,fun z => h.2.2 _ _ _ y z ▸ e⟩
  have pp (a b) (ba : BorelSet a c w) (p : Pre f a b) (i j) :
      PositiveAt ν a i j ↔ PositiveAt mu b i j :=
    ⟨fun ⟨u,e,t⟩ => ⟨u,(back _ _ ba p _).mp e,t⟩,fun ⟨u,e,t⟩ => ⟨u,(back _ _ ba p _).mpr e,t⟩⟩
  refine ⟨ν,⟨s,hs,g,?_,?_,?_,?_,?_⟩,back⟩
  · intro a x e
    obtain ⟨_,_,y⟩ := r _ _ e
    exact cut _ _ y
  · intro a x ea e
    obtain ⟨b,p,y⟩ := r _ _ e
    refine empty _ _ ?_ y
    intro u ub
    obtain ⟨v,_,t⟩ := (p u).mp ub
    exact ea _ t
  · intro i j rc ij
    have d' : Pre f c d := by
      intro x
      constructor
      · intro xd
        obtain ⟨y,e⟩ := hf.total xd
        exact ⟨_,e,hf.range e⟩
      rintro ⟨_,e,_⟩; exact hf.1.domain e
    obtain ⟨_,md,mc⟩ := full_cut Z hw hm full
    exact (pp c d ((hs c).mp hs.sigma.1.2.1) d' _ _).mpr
      ((pos_read hm md).mpr ((pos_read hm mc).mp (unit _ _ rc ij)))
  · intro a b v r' p q ga gb dis j gv
    obtain ⟨A,pa,ma⟩ := r _ _ ga
    obtain ⟨B',pb,mb⟩ := r _ _ gb
    obtain ⟨V,pv,mv⟩ := r _ _ gv
    refine add _ _ _ _ _ _ ma mb ?_ ?_ mv
    · intro x xa xb
      obtain ⟨y,e,l⟩ := (pa _).mp xa
      exact dis y l ((pb.eval hf e).mp xb)
    intro x
    by_cases xd : x ∈ₘ d
    · obtain ⟨y,e⟩ := hf.total xd
      rw [pv.eval hf e,j y,pa.eval hf e,pb.eval hf e]
    exact iff_of_false (fun h => xd (pv.sub hf.1 _ h))
      (fun h => xd (h.elim (pa.sub hf.1 _) (pb.sub hf.1 _)))
  intro F a i j y inc u rc
  obtain ⟨b,p⟩ := pre_exists Z hf.1 a
  obtain ⟨G,hG,su,o⟩ := pull_sequence Z hf y.1 u p
  have m (n x) (q : Get F n x) := (hs _).mp (y.range q)
  have ng : MapTo G w s := by
    refine ⟨hG,?_⟩
    intro n x e
    obtain ⟨z,t,v⟩ := o _ _ e
    exact (hs _).mpr (pull (m _ _ t) v)
  have mon : Increasing G := by
    intro n l x z nl e v a ax
    obtain ⟨a',t,q⟩ := o _ _ e
    obtain ⟨b',l',s⟩ := o _ _ v
    obtain ⟨y,h,ya⟩ := (q _).mp ax
    exact (s.eval hf h).mpr (inc _ _ _ _ nl t l' _ ya)
  rw [pp a b (BorelSet.seq u y.1 m) p,cont G b i j ng mon su rc]
  constructor
  · rintro ⟨n,x,e,l⟩
    obtain ⟨z,t,v⟩ := o _ _ e
    exact ⟨n,z,t,(pp _ _ (m _ _ t) v i j).mpr l⟩
  rintro ⟨n,x,e,l⟩
  obtain ⟨v,hv⟩ := hG.2.1 _ (y.1.domain e)
  obtain ⟨z,t,q⟩ := o _ _ hv
  obtain rfl := y.single e t
  exact ⟨n,v,hv,(pp _ _ (m _ _ t) q i j).mp l⟩

#print axioms push_exists
end IU892Transfer
