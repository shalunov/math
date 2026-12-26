import IU4102AnchoredRealMask
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def DistinctNodes (E r g : V) : Prop :=
  ∀ k l x y, val g k x → val g l y → rel E r x y → k = l

/-- On a fixed good earlier tree the actual path reader is injective
on the entire set of raw paths. The equality test of the upper
bound didn't require that tree to have distinct node values; this
genuine reverse direction does. -/
theorem fixedLimitPathExact (H : ZF V) {w a L C E Q W R i p q f g : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ia : i ∈ a) (li : lim i) (hR : fam R (el i))
    (good : ∀ j g, val R j g → RankedRoster w C j g)
    (bank : PhysicalWordBijections w a L W) (dom : ∀ k, LadderDomain L i k ↔ k ∈ w)
    (distinct : ∀ n r t, rel L i n r → val R r t → DistinctNodes E r t)
    (gp : maps p w w) (gq : maps q w w) (fp : PathOutput w L W R i p f) (fq : PathOutput w L W R i q g) :
    rel E i f g ↔ p = q := by
  have words : PhysicalWordBank w L i W :=
    ⟨bank.distinct,fun n r b nr sb => by
      obtain ⟨e,re,ge,_,_⟩ := bank.slots i n r b ia nr sb
      exact ⟨e,re,ge⟩⟩
  constructor
  · intro e
    have compare : ∀ n, n ∈ w → ∀ x, val p n x → val q n x := by
      intro n nw x nx
      obtain ⟨y,ny⟩ := total gq nw
      obtain ⟨u,nu⟩ := total fp.1 nw
      obtain ⟨v,nv⟩ := total fq.1 nw
      obtain ⟨_,r,t,b,g₀,k,nr,pt,rb,bk,rg,gk⟩ := (fp.2 n u).mp nu
      obtain ⟨_,r',t',b',g₀',k',nr',pt',rb',bk',rg',gk'⟩ := (fq.2 n v).mp nv
      have e' := ladderRankUnique lad nr' nr
      subst r'
      have e' := bank.distinct r b' b rb' rb
      subst b'
      have e' := unique hR rg' rg
      subst g₀'
      have uv : rel E r u v := by
        rcases ((relSame H tw (.inl ia)).mp e).2.2 with ⟨vr,_⟩|⟨j,s,_,_⟩|⟨_,h⟩
        · exact (li.1 vr).elim
        · exact (li.2 ⟨j,s⟩).elim
        · exact h n r u v nr nu nv
      have e' := distinct n r g₀ nr rg k k' u v gk gk' uv
      subst k'
      obtain ⟨ell,_,se,ph⟩ := pt
      obtain ⟨ell',_,se',qh⟩ := pt'
      obtain ⟨e',re,_,_,ie⟩ := bank.slots i n r ell ia nr se
      have e'' := bank.distinct r e' b re rb
      subst e'
      have e' := ie t' t k bk' bk
      subst t'
      have e' := succEq H se' se
      subst ell'
      have x' := (valPast ph).mpr ⟨succMem se,nx⟩
      have y' := (valPast qh).mpr ⟨succMem se,ny⟩
      have et := unique (pastMaps gp (fun l h => (omegaOrd H hw).1 ell
        (show ell ∈ w from (succEq H (hw.1.2 n nw).choose_spec.2 se) ▸ (hw.1.2 n nw).choose_spec.1) l h) ph) x' y'
      exact et.symm ▸ ny
    exact graphValUnique H gp gq (fun n x => ⟨fun nx => compare n (typed gp nx).1 x nx,
      fun nx => by
        have nw := (typed gq nx).1
        obtain ⟨y,ny⟩ := total gp nw
        exact (unique gq (compare n nw y ny) nx) ▸ ny⟩)
  · intro e
    subst q
    obtain ⟨F',cf,ef⟩ := actualPathOutput H hw lad tw (.inl ia) li gp hR good words dom
    have ff := (ef f).mp fp
    have gg := (ef g).mp fq
    subst f; subst g
    exact (towerEquiv H tw lad ha (.inl ia)).1 F' cf

end IU4102.Native
