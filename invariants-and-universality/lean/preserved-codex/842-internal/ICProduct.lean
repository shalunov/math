import ICSum
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k n f g p r s : V} {X Y U T : V → Prop}
def taggedMap (z w f g a b : V) :=
  ∃ u v, (op z u a ∧ op z v b ∧ G f u v) ∨ (op w u a ∧ op w v b ∧ G g u v)

namespace ZF
variable (h : ZF z w)
include h

theorem taggedUnique (hf : bij f X U) (hg : bij g Y T)
    (ab : taggedMap z w f g a b) (ac : taggedMap z w f g a c) : b = c := by
  obtain ⟨u,v,uv⟩ := ab
  obtain ⟨x,y,xy⟩ := ac
  rcases uv with ⟨ua,vb,uv⟩ | ⟨ua,vb,uv⟩ <;>
    rcases xy with ⟨xa,yc,xy⟩ | ⟨xa,yc,xy⟩
  · rw [(opUnique xa ua).2] at xy
    rw [hf.1.1.unique xy uv (hf.1.1.typed uv).1] at yc
    exact h.opSingle vb yc
  · exact (h.wne (opUnique xa ua).1).elim
  · exact (h.wne (opUnique ua xa).1).elim
  · rw [(opUnique xa ua).2] at xy
    rw [hg.1.1.unique xy uv (hg.1.1.typed uv).1] at yc
    exact h.opSingle vb yc

theorem equipTag (nx : named X) (ny : named Y) (fx : equip X U) (gy : equip Y T) :
    equip (joinTag z w X Y) (joinTag z w U T) := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨f,bf⟩ := fx
  obtain ⟨g,bg⟩ := gy
  obtain ⟨r,fr,pr⟩ := h.assignOn (h.namedTag nx ny) (taggedMap z w f g) (by fm)
    (joinTag z w U T) (by
      rintro a ⟨x,⟨xa,xx⟩|⟨xa,yx⟩⟩
      · obtain ⟨v,xv⟩ := bf.1.1.val xx
        obtain ⟨b,vb⟩ := h.opExists z v
        have ab : taggedMap z w f g a b := ⟨_,_,.inl ⟨xa,vb,xv⟩⟩
        exact ⟨b,ab,fun _ t => h.taggedUnique bf bg t ab⟩
      · obtain ⟨v,xv⟩ := bg.1.1.val yx
        obtain ⟨b,vb⟩ := h.opExists w v
        have ab : taggedMap z w f g a b := ⟨_,_,.inr ⟨xa,vb,xv⟩⟩
        exact ⟨b,ab,fun _ t => h.taggedUnique bf bg t ab⟩) (by
      rintro _ _ _ ⟨u,v,⟨_,vb,uv⟩|⟨_,vb,uv⟩⟩
      · exact ⟨v,.inl ⟨vb,(bf.1.1.typed uv).2⟩⟩
      · exact ⟨v,.inr ⟨vb,(bg.1.1.typed uv).2⟩⟩)
  refine ⟨r,⟨fr,?_⟩,?_⟩
  · intro a b c ac bc
    obtain ⟨u,v,uv⟩ := ((pr _ _).mp ac).2
    obtain ⟨x,y,xy⟩ := ((pr _ _).mp bc).2
    rcases uv with ⟨ua,vc,uv⟩ | ⟨ua,vc,uv⟩ <;>
      rcases xy with ⟨xb,yc,xy⟩ | ⟨xb,yc,xy⟩
    · rw [(opUnique yc vc).2] at xy
      rw [bf.1.2 _ _ _ xy uv] at xb
      exact h.opSingle ua xb
    · exact (h.wne (opUnique yc vc).1).elim
    · exact (h.wne (opUnique vc yc).1).elim
    · rw [(opUnique yc vc).2] at xy
      rw [bg.1.2 _ _ _ xy uv] at xb
      exact h.opSingle ua xb
  · rintro b ⟨v,⟨vb,uv⟩|⟨vb,tv⟩⟩
    · obtain ⟨x,xv⟩ := bf.2 _ uv
      obtain ⟨a,xa⟩ := h.opExists z x
      exact ⟨a,(pr _ _).mpr ⟨⟨x,.inl ⟨xa,(bf.1.1.typed xv).1⟩⟩,
        x,v,.inl ⟨xa,vb,xv⟩⟩⟩
    · obtain ⟨x,xv⟩ := bg.2 _ tv
      obtain ⟨a,xa⟩ := h.opExists w x
      exact ⟨a,(pr _ _).mpr ⟨⟨x,.inr ⟨xa,(bg.1.1.typed xv).1⟩⟩,
        x,v,.inr ⟨xa,vb,xv⟩⟩⟩

theorem sizeTag (nx : named X) (ny : named Y) (sx : size w X i) (sy : size w Y j)
    (s : nsum z w i j k) : size w (joinTag z w X Y) k :=
  ⟨s.1,h.equipTrans (h.namedTag nx ny) (h.equipTag nx ny sx.2 sy.2) s.2⟩

theorem boxNext (i : V) (jr : succ j r) :
    equip (joinTag z w (box i j) (members i)) (box i r) := by
  have : Nonempty V := ⟨z⟩
  let P := fun a b => op z b a ∨ ∃ u, op w u a ∧ op u j b
  obtain ⟨f,ff,pf⟩ := h.assignOn (h.namedTag (h.namedBox i j) (.ofSet i)) P (by fm)
    (box i r) (by
      rintro a ⟨x,⟨xa,_⟩|⟨xa,_⟩⟩
      · refine ⟨x,.inl xa,?_⟩
        rintro b (ba|⟨u,ua,_⟩)
        · exact (opUnique ba xa).2
        · exact (h.wne (opUnique ua xa).1).elim
      · obtain ⟨b,xb⟩ := h.opExists x j
        refine ⟨b,.inr ⟨x,xa,xb⟩,?_⟩
        rintro c (ca|⟨u,ua,uc⟩)
        · exact (h.wne (opUnique xa ca).1).elim
        · exact h.opSingle ((opUnique ua xa).2 ▸ uc) xb) (by
      rintro a b ⟨x,⟨xa,⟨u,v,ui,vj,o⟩⟩|⟨xa,xi⟩⟩ (ba|⟨t,ta,tb⟩)
      · exact ⟨u,v,ui,(jr _).mpr (.inl vj),(opUnique xa ba).2 ▸ o⟩
      · exact (h.wne (opUnique ta xa).1).elim
      · exact (h.wne (opUnique xa ba).1).elim
      · exact ⟨x,j,xi,(jr _).mpr (.inr rfl),(opUnique ta xa).2 ▸ tb⟩)
  have prev {a c : V} (ac : G f a c) (ca : op z c a) {v : V} (vc : op v j c) :
      False := by
    rcases (ff.typed ac).1 with ⟨p,⟨pa,⟨x,y,_,yj,o⟩⟩|⟨pa,_⟩⟩
    · rw [(opUnique pa ca).2] at o
      exact h.irreflexive j ((opUnique o vc).2 ▸ yj)
    · exact h.wne (opUnique pa ca).1
  refine ⟨f,⟨ff,?_⟩,?_⟩
  · intro a b c ac bc
    rcases ((pf _ _).mp ac).2 with ca|⟨u,ua,uc⟩ <;>
      rcases ((pf _ _).mp bc).2 with cb|⟨v,vb,vc⟩
    · exact h.opSingle ca cb
    · exact (prev ac ca vc).elim
    · exact (prev bc cb uc).elim
    · exact h.opSingle ua ((opUnique vc uc).1 ▸ vb)
  · rintro b ⟨x,y,xi,yr,o⟩
    rcases (jr _).mp yr with yj|rfl
    · obtain ⟨a,ba⟩ := h.opExists z b
      exact ⟨a,(pf _ _).mpr ⟨⟨b,.inl ⟨ba,x,y,xi,yj,o⟩⟩,.inl ba⟩⟩
    · obtain ⟨a,xa⟩ := h.opExists w x
      exact ⟨a,(pf _ _).mpr ⟨⟨x,.inr ⟨xa,xi⟩⟩,.inr ⟨x,xa,o⟩⟩⟩

theorem prodZero (i : V) : nprod w i z z :=
  h.sizeEmpty (fun _ ⟨_,_,_,vz,_⟩ => h.empty _ vz)

theorem prodStep (ni : N w i) (p : nprod w i j k) (jr : succ j r)
    (s : nsum z w k i n) : nprod w i r n := by
  have t := h.sizeTag (h.namedBox i j) (.ofSet i) p (h.natSize ni) s
  exact ⟨t.1,h.equipTrans (h.namedBox i r)
    (h.equipSymm (h.namedBox i r) (h.boxNext i jr)) t.2⟩

theorem prodUnique (s : nprod w i j k) (t : nprod w i j n) : k = n :=
  h.sizeUnique (h.namedBox i j) s t

theorem prodExists (ni : N w i) (nj : N w j) : ∃! k, nprod w i j k := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨k,hk⟩ := h.induct (fun j => ∃ k, nprod w i j k) (by fm)
    ⟨z,h.prodZero i⟩ (by
      rintro a b _ ab ⟨r,p⟩
      obtain ⟨n,s,_⟩ := h.sumExists p.1 ni
      exact ⟨n,h.prodStep ni p ab s⟩) j nj
  exact ⟨k,hk,fun _ t => h.prodUnique t hk⟩
end ZF
end IU842
