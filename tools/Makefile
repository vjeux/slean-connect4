# `make` builds all programs, each beside its source. They need Linux, g++ with C++20 and a processor with AVX-512: see README.md.
CXX = g++
CXXFLAGS = -O3 -march=native -std=c++20 -pthread -Wall
PROGRAMS = boards/search boards/shrink boards/check-rules heights/search heights/two-ended heights/check-two-ended common/fit

all: $(PROGRAMS)

$(PROGRAMS): %: %.cpp $(wildcard common/*.h boards/*.h heights/*.h)
	$(CXX) $(CXXFLAGS) -o $@ $<

heights/check-two-ended: heights/two-ended.cpp

clean:
	rm -f $(PROGRAMS)

.PHONY: all clean
