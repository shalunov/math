import IU4102SlotFibres
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}

variable (trees : AddressTrees w a L W)
include trees

theorem AddressTrees.fibreUnique (H : ZF V) (siblings : Siblings w a L W i k b)
    (kd : FreeSlot a L W i k d) (bd : FreeSlot a L W i b d) : k = b := by
  rcases kd with ⟨plain,rfl⟩|⟨l,n,e,t,⟨la,ni⟩,ie,tk,nd⟩
  · exact ((freeSlotPlain plain).mp bd).symm
  rcases bd with ⟨plain,_⟩|⟨l',n',e',t',⟨la',ni'⟩,ie',tb,nd'⟩
  · exact (plain ⟨l,n,la,ni⟩).elim
  obtain ⟨ll,nn⟩ := trees.spaced.noOverlap l l' n n' i la la' ni ni'
  have ee := trees.words.distinct i e e' ie ie'
  subst l'; subst n'; subst e'
  have liml : lim l := by
    obtain ⟨_,lf,_⟩ := ni
    exact (typed trees.ladders.1 lf).1.2
  have nw := (trees.spaced.omegaSlots l la liml n).mp ⟨i,ni⟩
  obtain ⟨h,_,nh⟩ := trees.nats.1.2 n nw
  have ge := (trees.decode la ni nh ie).1
  have gt := (typed ge tk).1
  have gt' := (typed ge tb).1
  have et : t = t' := by
    apply sameGraph H gt gt'
    intro s x y sx sy
    rcases (nh s).mp (typed gt sx).1 with sn|rfl
    · rcases natCases H trees.nats n nw with zn|⟨j,jw,jn⟩
      · exact (zn s sn).elim
      obtain ⟨r,jr⟩ := (trees.spaced.omegaSlots l la liml j).mpr jw
      obtain ⟨g,rg,gg,_,ig⟩ := trees.words.slots l j r n la jr jn
      obtain ⟨u,tu⟩ := pastExists H t n
      obtain ⟨v,tv⟩ := pastExists H t' n
      have subn : sub n h := fun z zn => (nh z).mpr (.inl zn)
      have gu := pastMaps gt subn tu
      obtain ⟨m,um⟩ := total gg gu
      obtain ⟨p,vp⟩ := total gg (pastMaps gt' subn tv)
      have stem : ParentStem w a L i r n j := ⟨l,la,nw,jw,jn,ni,jr⟩
      have km : PhysicalParent w a L W i k r m :=
        ⟨n,j,t,u,e,g,stem,ie,tk,tu,rg,um⟩
      have bp : PhysicalParent w a L W i b r p :=
        ⟨n,j,t',v,e,g,stem,ie,tb,tv,rg,vp⟩
      have mp := (physicalParentUnique H trees.nats trees.ladders trees.spaced trees.words
        ((siblings r m).mp km) bp).2
      subst p
      have uv := ig u v m um vp
      subst v
      exact unique gu ((valPast tu).mpr ⟨sn,sx⟩) ((valPast tv).mpr ⟨sn,sy⟩)
    · exact (unique gt sx nd).trans (unique gt' nd' sy)
  subst t'
  exact unique ge tk tb


end IU4102.Native
