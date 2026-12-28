import IU4101InternalVirtualCrossCompare
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101InternalCollapse
open IU4102 IU4103 IU4102.Native IU4103.Form
universe u
variable {V : Type u} [Membership V V]

def BaseVirtual (w f B : V) : Prop :=
  RealRoster w B ∧ ∀ i x : V, val B i x ↔ i ∈ w ∧
    ∃ U : V, val f i U ∧ graph x (el w) Bits ∧ SupportBits w x U

def MaskVirtual (w f g B : V) : Prop :=
  graph B (el w) (fun m => sub m w) ∧ ∀ i m : V, val B i m ↔ i ∈ w ∧
    ∃ S : V, val f i S ∧ MaskFor w g S m

def PathVirtual (w A f s B : V) : Prop :=
  graph B (el w) (fun p => maps p w w) ∧ ∀ i p : V, val B i p ↔ i ∈ w ∧
    ∃ b : V, val f i b ∧ SectionTrack w A s b p

def baseVirtualF (w f B : Nat) : IU4102.F :=
  both (rankFamF w B) (.all (.all (iffF (valF (B+2) 1 0)
    (both (.mem 1 (w+2)) (ex (both (valF (f+3) 2 0)
      (both (binaryGraphF (w+3) 1) (supportBitsF (w+3) 1 0))))))))

def maskVirtualF (w f g B : Nat) : IU4102.F :=
  both (rankFamF w B) (.all (.all (iffF (valF (B+2) 1 0)
    (both (.mem 1 (w+2)) (ex (both (valF (f+3) 2 0)
      (maskForF (w+3) (g+3) 0 1)))))))

def pathVirtualF (w A f s B : Nat) : IU4102.F :=
  both (rankFamF w B) (.all (.all (iffF (valF (B+2) 1 0)
    (both (.mem 1 (w+2)) (ex (both (valF (f+3) 2 0)
      (sectionTrackF (w+3) (A+3) (s+3) 0 1)))))))

theorem baseVirtualS (s : Nat → V) (w f B : Nat) :
    sat (baseVirtualF w f B) s ↔ BaseVirtual (s w) (s f) (s B) := by
  simp only [baseVirtualF,BaseVirtual,rankFamS,sat,andS,iffS,valS,exS,binaryGraphS,supportBitsS,push]
  refine ⟨fun ⟨g,read⟩ => ⟨⟨?_,g.2⟩,read⟩,fun ⟨g,read⟩ => ⟨⟨?_,g.2⟩,read⟩⟩
  · intro p pp
    obtain ⟨x,y,hx,_,pair'⟩ := g.1 p pp
    have hit := (read x y).mp ⟨p,pp,pair'⟩
    exact ⟨x,y,hx,hit.2.choose_spec.2.1,pair'⟩
  · intro p pp
    obtain ⟨x,y,hx,_,pair'⟩ := g.1 p pp
    exact ⟨x,y,hx,trivial,pair'⟩

theorem maskVirtualS (s : Nat → V) (w f g B : Nat) :
    sat (maskVirtualF w f g B) s ↔ MaskVirtual (s w) (s f) (s g) (s B) := by
  simp only [maskVirtualF,MaskVirtual,rankFamS,sat,andS,iffS,valS,exS,maskForS,push]
  refine ⟨fun ⟨m,read⟩ => ⟨⟨?_,m.2⟩,read⟩,fun ⟨m,read⟩ => ⟨⟨?_,m.2⟩,read⟩⟩
  · intro p pp
    obtain ⟨x,y,hx,_,pair'⟩ := m.1 p pp
    have hit := ((read x y).mp ⟨p,pp,pair'⟩).2.choose_spec.2
    exact ⟨x,y,hx,fun k hk => ((hit k).mp hk).1,pair'⟩
  · intro p pp
    obtain ⟨x,y,hx,_,pair'⟩ := m.1 p pp
    exact ⟨x,y,hx,trivial,pair'⟩

theorem pathVirtualS (s : Nat → V) (w A f g B : Nat) :
    sat (pathVirtualF w A f g B) s ↔ PathVirtual (s w) (s A) (s f) (s g) (s B) := by
  simp only [pathVirtualF,PathVirtual,rankFamS,sat,andS,iffS,valS,exS,sectionTrackS,push]
  refine ⟨fun ⟨m,read⟩ => ⟨⟨?_,m.2⟩,read⟩,fun ⟨m,read⟩ => ⟨⟨?_,m.2⟩,read⟩⟩
  · intro p pp
    obtain ⟨x,y,hx,_,pair'⟩ := m.1 p pp
    have hit := ((read x y).mp ⟨p,pp,pair'⟩).2.choose_spec.2
    exact ⟨x,y,hx,hit.1,pair'⟩
  · intro p pp
    obtain ⟨x,y,hx,_,pair'⟩ := m.1 p pp
    exact ⟨x,y,hx,trivial,pair'⟩


def VirtualRow (w A F G i B : V) : Prop :=
  ∃ f g, val F i f ∧ val G i g ∧
    ((void i ∧ BaseVirtual w f B) ∨
      ((∃ j : V, succ j i) ∧ MaskVirtual w f g B) ∨
      (lim i ∧ PathVirtual w A f g B))

def virtualRowF (w A F G i B : Nat) : IU4102.F :=
  ex (ex (both (valF (F+2) (i+2) 1) (both (valF (G+2) (i+2) 0)
    (alt (both (voidF (i+2)) (baseVirtualF (w+2) 1 (B+2)))
      (alt (both (ex (succF 0 (i+3))) (maskVirtualF (w+2) 1 0 (B+2)))
        (both (limF (i+2)) (pathVirtualF (w+2) (A+2) 1 0 (B+2))))))))

theorem virtualRowS (s : Nat → V) (w A F G i B : Nat) :
    sat (virtualRowF w A F G i B) s ↔ VirtualRow (s w) (s A) (s F) (s G) (s i) (s B) := by
  simp only [virtualRowF,VirtualRow,andS,orS,exS,valS,voidS,succS,limS,
    baseVirtualS,maskVirtualS,pathVirtualS,push]

theorem virtualRow_unique (H : ZF V) {w a A F G i B B' : V}
    (ef : fam F (el a)) (eg : fam G (el a))
    (R : VirtualRow w A F G i B) (R' : VirtualRow w A F G i B') : B = B' := by
  obtain ⟨f,g,fv,gv,h⟩ := R
  obtain ⟨f',g',fv',gv',h'⟩ := R'
  have fEq := unique ef fv' fv
  have gEq := unique eg gv' gv
  subst f'
  subst g'
  rcases h with ⟨h,b⟩|⟨⟨j,h⟩,b⟩|⟨h,b⟩ <;> rcases h' with ⟨h',b'⟩|⟨⟨j',h'⟩,b'⟩|⟨h',b'⟩
  · exact graphValUnique H b.1 b'.1 (fun k u => (b.2 k u).trans (b'.2 k u).symm)
  · exact (h j' (succMem h')).elim
  · exact (h'.1 h).elim
  · exact (h' j (succMem h)).elim
  · exact graphValUnique H b.1 b'.1 (fun k u => (b.2 k u).trans (b'.2 k u).symm)
  · exact (h'.2 ⟨j,h⟩).elim
  · exact (h.1 h').elim
  · exact (h.2 ⟨j',h'⟩).elim
  · exact graphValUnique H b.1 b'.1 (fun k u => (b.2 k u).trans (b'.2 k u).symm)

structure VirtualPayloadInputs (w a A F G : V) : Prop where
  f : fam F (el a)
  g : fam G (el a)
  base : ∀ i f : V, val F i f → void i → ∃ K, maps f w K ∧ ∀ U : V, U ∈ K → sub U w
  succ : ∀ i j f : V, val F i f → IU4102.succ j i → ∃ K, maps f w K
  lim : ∀ i f g : V, val F i f → val G i g → IU4102.lim i →
    ∃ K, maps f w K ∧ maps g A w ∧ ∀ b : V, b ∈ K → maps b w A

theorem simultaneous_raw_virtual_payload (H : ZF V) {w a A F G : V} (hw : omega w)
    (V' : VirtualPayloadInputs w a A F G) :
    ∃ D : V, RawAddressData w a D ∧ ∀ i B : V, val D i B ↔ i ∈ a ∧ VirtualRow w A F G i B := by
  classical
  have produce (i : V) (ia : i ∈ a) : ∃ B, VirtualRow w A F G i B := by
    obtain ⟨f,fv⟩ := total V'.f ia
    obtain ⟨g,gv⟩ := total V'.g ia
    by_cases z : void i
    · obtain ⟨K,m,l⟩ := V'.base i f fv z
      obtain ⟨B,b,bs⟩ := base_virtual_roster H hw m l
      exact ⟨B,f,g,fv,gv,.inl ⟨z,b,bs⟩⟩
    by_cases su : ∃ j : V, succ j i
    · obtain ⟨j,s⟩ := su
      obtain ⟨K,m⟩ := V'.succ i j f fv s
      obtain ⟨B,b,bs⟩ := mask_roster (g := g) H m
      exact ⟨B,f,g,fv,gv,.inr (.inl ⟨⟨j,s⟩,b,bs⟩)⟩
    have li : lim i := ⟨z,su⟩
    obtain ⟨K,m,sm,legal⟩ := V'.lim i f g fv gv li
    obtain ⟨B,b,bs⟩ := collapsed_path_roster H sm m legal
    exact ⟨B,f,g,fv,gv,.inr (.inr ⟨li,b,bs⟩)⟩
  obtain ⟨D,dm,rd⟩ := makeGraph (A := el a) (B := fun _ => True) H
    ⟨a,fun _ => Iff.rfl⟩ (VirtualRow w A F G)
    (ex (both (pairF 1 2 0) (virtualRowF 3 4 5 6 2 0)))
    (push w (push A (push F fun _ => G)))
    (by intros; simp only [exS,andS,pairS,virtualRowS,push])
    (fun _ _ _ _ => trivial) (by
      intro i ia
      obtain ⟨B,h⟩ := produce i ia
      exact ⟨B,fun C => ⟨fun c => virtualRow_unique H V'.f V'.g c h,
        fun e => e.symm ▸ h⟩⟩)
  refine ⟨D,⟨dm,?_,?_,?_⟩,rd⟩
  · intro i f v z
    rcases ((rd i f).mp v).2 with ⟨_,_,_,_,⟨_,b⟩|⟨⟨j,s⟩,_⟩|⟨l,_⟩⟩
    · exact b.1
    · exact (z j (succMem s)).elim
    · exact (l.1 z).elim
  · intro i j f v su
    rcases ((rd i f).mp v).2 with ⟨_,_,_,_,⟨e,_⟩|⟨_,b⟩|⟨l,_⟩⟩
    · exact (e j (succMem su)).elim
    · exact b.1
    · exact (l.2 ⟨j,su⟩).elim
  · intro i f v li
    rcases ((rd i f).mp v).2 with ⟨_,_,_,_,⟨e,_⟩|⟨⟨j,su⟩,_⟩|⟨_,b⟩⟩
    · exact (li.1 e).elim
    · exact (li.2 ⟨j,su⟩).elim
    · exact b.1

end IU4101InternalCollapse
