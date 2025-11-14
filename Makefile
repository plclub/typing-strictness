COQMAKEFILE=CoqMakefile
LIBNAME=strictness

.PHONY: coq clean fullclean

# compile all .v files in _CoqProject
coq: CoqSrc.mk $(VFILES)
	make -f CoqSrc.mk

CoqSrc.mk: _CoqProject
	 coq_makefile -arg '-w -variable-collision,-meta-collision,-require-in-module,-notation-overridden' -f _CoqProject -o CoqSrc.mk

# Remove compiled files
clean:
	make -f CoqSrc.mk clean

# Compile all .v files
fullmake: _CoqProject coq

# Add all .v files to _CoqProject
_CoqProject :
	{ echo "-R . $(LIBNAME) " ; ls autosubst2/*.v common/*.v cbpv/*.v cbn/*.v absence/*.v absence/*/*.v; } > _CoqProject

# Remove compiled files
fullclean: clean
	rm -f *.vo *.vok *.vos *.glob .*.aux
	rm -f */*.vo */*.vok */*.vos */*.glob */.*.aux
	rm -f */*/*.vo */*/*.vok */*/*.vos */*/*.glob */*/.*.aux
	rm -f .CoqSrc.mk.d CoqSrc CoqSrc.conf CoqSrc.mk CoqSrc.mk.conf
	rm -f _CoqProject

%.vo: %.v CoqSrc.mk
	make -f CoqSrc.mk $*.vo

vos:  CoqSrc.mk
	@make -f CoqSrc.mk vos

%.vos:  %.v CoqSrc.mk
	@make -f CoqSrc.mk $*.vos
