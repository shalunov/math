import IU845TestLink
import IU844QuotIso
import ICCountable
namespace IU845.Join
universe u
variable {M : Type u} [L.Structure M]
variable {z w C c f g o Y q μ τ ρ n r p a b d x y v A B D' E' h i j k s t X F : M}
set_option maxRecDepth 6200
set_option maxHeartbeats 3500000
attribute [local instance] same
variable {β : Base M} {l m u' : Fr β}
attribute [local instance] IU844.donorStructure
variable {S E ν T U σ : M}

theorem properties (Z : ZF M) (hw : Omega w) (ez : EmptySet z) (pc : Power w C) :
    ∃ c f g E, IU844.Cantor w c ∧ IU844.CantorIso w C c f g ∧
      IU844.GeneratedBy w C E (IU842.opens w C) ∧ ∀ A, A ∈ₘ E ↔ Borel w C A := by
  have zf := sameZF Z
  have Lk : IU844.Bridge z w := ⟨zf,ez,hw⟩
  obtain ⟨i,si,iw⟩ := hw.1.2 z (zf.zmem hw ez)
  obtain ⟨b,sb,_⟩ := hw.1.2 i iw
  obtain ⟨c,fs⟩ := zf.mapsSpace w b
  have hc : IU844.Cantor w c := ⟨b,⟨z,i,ez,si,sb⟩,fs⟩
  obtain ⟨C',f,g,iso⟩ := Lk.iso hc
  have e : C' = C := Z.ext _ _ (fun x => (iso.power x).trans (pc x).symm)
  subst C'
  obtain ⟨E,_,gen⟩ := Lk.sigma C
  obtain ⟨j,hj,inj⟩ := Lk.donor.countableTree
  have tree : Graph j (Tree w) (fun i => i ∈ₘ w) := hj
  exact ⟨c,f,g,E,hc,iso,gen,events Z hw pc tree inj gen⟩

theorem chart (iso : IU844.CantorIso w C c f g) : Chart w C c f g :=
  ⟨iso.dec,iso.enc,iso.inv,iso.prefixEq⟩

theorem pushFair (Z : ZF M) (hw : Omega w) (ho : One w o) (fair : Fair w C o μ)
    (iso : IU844.CantorIso w C c f g)
    (gen : IU844.GeneratedBy w C E (IU842.opens w C)) (dom : ∀ A, A ∈ₘ E ↔ Borel w C A) :
    ∃ ν, IU844.Fair w c ν ∧ CoinLink f μ ν ∧ CoinLink g ν μ := by
  have zf := sameZF Z
  obtain ⟨D,bor⟩ := IU844.Join845.domain zf w c
  have law := lawOut Z hw dom gen.1 fair.1.1
  obtain ⟨ν,lv,push⟩ := (iso.decMap zf bor gen).push zf bor.1 law
  have back : CoinLink g ν μ := by
    intro A B v av pre
    have ad := law.2.1.domain av
    have bd := (iso.encMap zf bor gen).2 A B ad pre
    exact (push.2 B A v bd (iso.forth pre (gen.1.2.1 A ad))).mpr av
  refine ⟨ν,⟨⟨⟨D,bor,lv⟩,o,back _ _ _ fair.1.2 iso.enc.pre_full,one.mp ho⟩,?_⟩,
    fun A B v av pre => (push.2 A B v (push.1.domain av) pre).mp av,back⟩
  intro n a nw ac
  obtain ⟨x,ax⟩ := iso.enc.1.total ac
  obtain ⟨A,ca⟩ := Z.cylinder C n x
  obtain ⟨v,av,dy⟩ := fairCyl Z hw fair nw (iso.enc.2 _ _ ac ax) ca
  obtain ⟨B,pre⟩ := zf.preimage iso.enc.1 A
  refine ⟨B,v,?_,back _ _ _ av pre,dy⟩
  intro b
  constructor
  · intro bb
    obtain ⟨y,ya,by'⟩ := (pre b).mp bb
    exact ⟨iso.enc.1.domain by',(iso.prefixEq x y a b n ((iso.inv x a).mpr ax)
      ((iso.inv y b).mpr by') nw).mp ((ca y).mp ya).2⟩
  · rintro ⟨bc,ab⟩
    obtain ⟨y,by'⟩ := iso.enc.1.total bc
    exact (pre b).mpr ⟨y,(ca y).mpr ⟨iso.enc.2 _ _ bc by',
      (iso.prefixEq x y a b n ((iso.inv x a).mpr ax) ((iso.inv y b).mpr by') nw).mpr ab⟩,by'⟩
end IU845.Join
